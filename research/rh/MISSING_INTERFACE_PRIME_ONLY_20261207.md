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

## Correction: `hBridge` is already closed (eventual form)

The first version of this note listed `hBridge` as the next open target.
That was wrong. `main` already has, in `AEGISOverlay/`:

- `RHSignedPrimeConvolutionIntegrabilityV7.lean`, which discharges
  `EventuallyArithmeticConvolutionsIntegrableV6`;
- `RHSignedPrimeIntervalExtensionV8.lean`, which proves
  `eventually_finite_chebyshev_integral_extends_v8`,
  `eventual_signed_prime_equals_combined_v8` and
  `eventual_reflected_kernel_remainder_bounded_v8`
  (bounded remainder for `t ≥ T`);
- `riemannHypothesis_of_prime_only_subexponential_growth_v8
  (hPrime : SubexponentialAtTopV1 (primeOnlyOrbitV1 detectingPacket)) :
  RiemannHypothesis`.

Both files compile and pass the axiom audit in CI: run 44432784878,
workflow `rh-snowflake-log23-globalization-v1.yml`, steps "Compile and
audit Chebyshev V7 ..." and "... V8 ...", both `success`. The receipts
`research/rh/integration/PR63_*_V7_RECEIPT.json` and `..._V8_RECEIPT.json`
still say `SOURCE_CANDIDATE_UNCOMPILED`. They are stale.

So the Weil/L138 line has one input left, `hPrime`, and it is
RH-equivalent. The full (`t ≥ 0`) form `FixedKernelArithmeticRemainderBoundedV1`
is not needed for the direction `hPrime → RH`. The reverse direction
with only the eventual bridge is not stated in the repository.

Check of the mathematics, done by hand (not in Lean): with
`W = WeilAutocorrelationV1 g` and `W_t(x) = W(e^t x)`, Mellin scaling
gives `K(-t) = e^{t/2} * sum over zeros of M[W_t](rho)`. The explicit
formula and the two moment conditions give
`-K(-t) = e^{t/2} * RHS(W_t)`. For large `t`, only the prime terms with
`n ~ e^t` and the archimedean integral remain. Integrating by parts
against `psi` gives the orbit with kernel `h' + h/2`, where
`h(u) = e^{u/2} W(e^u) = logCorrelationV25 g u`. The archimedean rest is
`O(e^{-t/2})`. This agrees with what V5 to V8 prove.

## Status

- V7/V8: compiled in CI (run above). Not replayed locally in this pass.
- Nothing here proves RH or any part of it.
