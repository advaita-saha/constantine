# Constantine
# Copyright (c) 2018-2019    Status Research & Development GmbH
# Copyright (c) 2020-Present Mamy André-Ratsimbazafy
# Licensed and distributed under either of
#   * MIT license (license terms in the root directory or at http://opensource.org/licenses/MIT).
#   * Apache v2 license (license terms in the root directory or at http://www.apache.org/licenses/LICENSE-2.0).
# at your option. This file may not be copied, modified, or distributed except according to those terms.

import
  constantine/platforms/isa_arm64/simd_neon,
  constantine/platforms/primitives,
  ./keccak_generic

{.localpassC:"-march=armv8.2-a+sha3".}

# Keccak-f[1600] on two states, with ARM64's SHA3 instructions
# --------------------------------------------------------------------------------
#
# A NEON register holds two 64-bit lanes: register i holds lane i of both states.
# The SHA3 extension (FEAT_SHA3, optional from Armv8.2-A) fuses the operations of a round:
# - EOR3, a xor b xor c:      θ's column parities, two per column
# - RAX1, a xor rotl(b, 1):   θ's D[x] = C[x-1] xor rotl(C[x+1], 1)
# - XAR,  rotr(a xor b, n):   θ's D applied to a lane and ρ's rotation of it,
#                             π being only the register the result goes to
# - BCAX, a xor (b and not c): χ
# A round of both states is 10 EOR3, 5 RAX1, 24 XAR, 25 BCAX and 2 EOR,
# about 33 instructions a state where the scalar permutation needs about 100.
# The 25 lanes, and θ's D or the lanes ρ and π produce, fit in the 32 NEON registers.
#
# Apple's cores have FEAT_SHA3 since the A13, so every Apple silicon Mac has it,
# and so do Arm's Neoverse V1 and, when the crypto extension is included, Armv9 cores.
# Cortex-A76 (Raspberry Pi 5), A72 (Raspberry Pi 4) and Neoverse N1 don't.
#
# References:
# - Arm A64 instruction set, EOR3, RAX1, XAR and BCAX
#   https://developer.arm.com/documentation/ddi0602/latest/SIMD-FP-Instructions
# - Hanno Becker and Matthias J. Kannwischer, 2022,
#   Hybrid scalar/vector implementations of Keccak and SPHINCS+ on AArch64

# No exceptions allowed in core cryptographic operations
{.push raises: [].}
{.push checks: off.}

template xorRotl(a, d: uint64x2_t, r: static int): uint64x2_t =
  ## rotl(a xor d, r), one XAR: a rotation right by 64 - r
  when r == 0:
    veorq_u64(a, d)
  else:
    vxarq_u64(a, d, cint(64 - r))

func permute_x2_arm64_sha3*(a, b: var array[25, uint64]) =
  ## The 24 rounds of Keccak-f[1600] on `a` and on `b` at once, in place,
  ## lane x + 5y holding A[x, y] as in `keccak_f1600`.
  ## `a` and `b` may be the same state, which is then permuted once,
  ## as both are loaded before either is stored.
  ## They need no particular alignment.
  const Rho = genRho()

  var A {.noInit.}: array[25, uint64x2_t]  # the state: lane i of `a` and of `b`
  var B {.noInit.}: array[25, uint64x2_t]  # the lanes after θ, ρ and π
  var C {.noInit.}: array[5, uint64x2_t]   # θ's column parities
  var D {.noInit.}: array[5, uint64x2_t]   # θ's D

  # Two lanes of each state per load, zipped into the two registers of those lanes
  staticFor k, 0, 12:
    let lanesA = vld1q_u64(a[2*k].addr)
    let lanesB = vld1q_u64(b[2*k].addr)
    A[2*k]   = vzip1q_u64(lanesA, lanesB)
    A[2*k+1] = vzip2q_u64(lanesA, lanesB)
  A[24] = vcombine_u64(vld1_u64(a[24].addr), vld1_u64(b[24].addr))

  for round in 0 ..< 24:
    # θ: the column parities, and D[x] = C[x-1] xor rotl(C[x+1], 1)
    staticFor x, 0, 5:
      C[x] = veor3q_u64(veor3q_u64(A[x], A[x+5], A[x+10]), A[x+15], A[x+20])
    staticFor x, 0, 5:
      D[x] = vrax1q_u64(C[(x+4) mod 5], C[(x+1) mod 5])

    # θ, ρ and π: B[y, 2x+3y] = rotl(A[x, y] xor D[x], ρ[x, y])
    staticFor y, 0, 5:
      staticFor x, 0, 5:
        B[y + 5*((2*x + 3*y) mod 5)] = xorRotl(A[x + 5*y], D[x], Rho[x + 5*y])

    # χ: A[x, y] = B[x, y] xor (not B[x+1, y] and B[x+2, y])
    staticFor y, 0, 5:
      staticFor x, 0, 5:
        A[x + 5*y] = vbcaxq_u64(B[x + 5*y], B[(x+2) mod 5 + 5*y], B[(x+1) mod 5 + 5*y])

    # ι
    A[0] = veorq_u64(A[0], vdupq_n_u64(KRC[round]))

  # Unzipped back, two lanes of each state per store
  staticFor k, 0, 12:
    vst1q_u64(a[2*k].addr, vzip1q_u64(A[2*k], A[2*k+1]))
    vst1q_u64(b[2*k].addr, vzip2q_u64(A[2*k], A[2*k+1]))
  vst1_u64(a[24].addr, vget_low_u64(A[24]))
  vst1_u64(b[24].addr, vget_high_u64(A[24]))
