# L138 local proof replay

| Step | Declaration | Source commit | `lean --trust=0` | `leanchecker` |
| --- | --- | --- | --- | --- |
| Matrix and perturbation transfer | `CvSL138ChecksV1.compressedGap_nonneg_of_checks` | `3a01c48ae2426704a647d1a2d1206a6e981c05d2` | 0 | 0 |
| Projector and analytic assembly | `CvSL138ActualGapV1.gap_eq`, `compressedGap_eq` | `3a01c48ae2426704a647d1a2d1206a6e981c05d2` | 1 locally, missing `CvSL138ProjectorV1.olean` | pending |
| Conditional row bound | `CvSL138HBV1.hB_of_checks` | `3a01c48ae2426704a647d1a2d1206a6e981c05d2` | pending assembly replay | pending |
