# Missing interface: prime-only growth producer (7 Dec 2026)

This answers the "next falsifiable step" in `RH_PROOF_JUNCTIONS_20261008.md`.

## Search

Searched the tips of all 109 `origin` branches (`git grep`, `*.lean`) for
`SubexponentialAtTopV1` and `FixedKernelArithmeticRemainderBoundedV1`.
Every occurrence is one of:

- a hypothesis (`hPrime`, `hBridge`, `hA`, `hG`);
- a transfer lemma that needs another `SubexponentialAtTopV1` hypothesis
  (`subexponential_of_bounded_difference_v1`,
  `combinedArithmetic_subexponential_iff_primeOnly_v1`);
- the equivalence `prime_only_subexponential_iff_rh_of_reflected_bridge`.

No branch has an unconditional producer of either proposition.

## Why a producer of `hPrime` cannot be expected

`AEGISOverlay/RHPrimeOnlyReflectedBridgeV2.lean` proves, from source:

```
prime_only_subexponential_iff_rh_of_reflected_bridge
  (hBridge : ReflectedFixedKernelArithmeticRemainderBoundedV2) :
  SubexponentialAtTopV1 (primeOnlyOrbitV1 detectingPacket) ↔ RiemannHypothesis
```

`ReflectedFixedKernelArithmeticRemainderBoundedV2` has the same body as
`FixedKernelArithmeticRemainderBoundedV1`. So, once `hBridge` holds, an
unconditional `hPrime` is a proof of RH. Searching for it is searching for
a proof of RH.

## The only input that is not RH-equivalent

`hBridge`: on `t ≥ 0`, `-K_g(-t)` minus the combined arithmetic orbit is
bounded, for the fixed moment-zero `detectingPacket`. By the explicit
formula the difference should consist of the pole terms and the
archimedean term only. This is a statement about the explicit formula,
not about the location of the zeros. It is the next target.

## Status

- Not compiled in this pass: this checkout has no `.lake` build. The
  statements above are read from the source files.
- Nothing here proves RH or any part of it.
