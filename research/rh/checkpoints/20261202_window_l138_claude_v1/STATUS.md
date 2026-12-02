# L138 local proof replay

| Step | Declaration | Source commit | `lean --trust=0` | `leanchecker` |
| --- | --- | --- | --- | --- |
| Matrix and perturbation transfer | `CvSL138ChecksV1.compressedGap_nonneg_of_checks` | `3a01c48ae2426704a647d1a2d1206a6e981c05d2` | 0 | 0 |
| Projector and analytic assembly | `CvSL138ActualGapV1.gap_eq`, `compressedGap_eq` | `3a01c48ae2426704a647d1a2d1206a6e981c05d2` | 1 locally, missing `CvSL138ProjectorV1.olean` | pending |
| Conditional row bound | `CvSL138HBV1.hB_of_checks` | `3a01c48ae2426704a647d1a2d1206a6e981c05d2` | pending assembly replay | pending |
| Allowance maxima and integer comparison | `CvSL138AllowanceFarMaxV1.lowRows_eq`, `farRows_eq`, `CvSL138AllowanceFarColumnsV1.farColumns_eq`, `CvSL138AllowanceNumeralsV1.scalarCheck` | `ea26403812aee5dab6cfaff21569a2cd4bf14dc7` | 0 (86 modules) | 0 (86 modules) |
| Allowance assembly | `CvSL138AllowanceRemainingV1.allowance_ok_of_remaining` | `ea26403812aee5dab6cfaff21569a2cd4bf14dc7` | 0 | 0 |
| Tail maximum and allowance assembly | `CvSL138AllowanceTailMaxV1.tailRows_eq`, `allowance_ok_of_sums` | `ad74218c76750b332ba9fe80e6afc552945978a7` | 0 (185 modules) | 0 (185 modules) |
| Physical matrix margin | `CvSL138MatrixMarginV1.centre_margin` | `ad74218c76750b332ba9fe80e6afc552945978a7` | 0 | 0 |
| Combined checkpoint replay | `CvSL138ActualGapV1`, `CvSL138HBV1.hB_of_checks`, `CvSWindowL138OfChecksV1.window_13_16_of_checks` | `1d297248e18ce5d622fa1f55d77c75be464f2b57` | 0 | 0 |
| Exact reflection of the model caches | `CvSL138CentreReflectionV1.moment_even_reflect`, `moment_one_reflect`, `farDiag_reflect`, `nearNumer_false_reflect`, `nearNumer_true_reflect` | `4f9b4a692fb62660c4171aafe17c76878b1349fb` | 0 | 0 |
| Near perturbation sum | `CvSL138AllowanceNearClosedV1.nearErrorSum_eq`, `allowance_ok_of_models` | `e23cba4c3467efc5f3efaee88033c6e54d5b3dd6` | 0 (67 new modules) | 0 (target); per-module replay in progress |
| Near sum dependency replay | `CvSL138AllowanceNearClosedV1.nearErrorSum_eq`, `CvSL138AllowanceNearDenomV1.denomData_eq` | `0b6328ffc6921f849ab0629e371a4977d9064035` | 0 (68 new modules) | 0 (68 new modules) |
| Exact far base reflection | `CvSL138CentreReflectionV1.farBase_reflect` | `0b6328ffc6921f849ab0629e371a4977d9064035` | 0 | 0 |
