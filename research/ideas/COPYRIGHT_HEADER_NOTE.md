# Copyright header note (2026-12-08)

The 16-line Apache copyright header was prepended to the files below for the repository copyright check. Nothing else changed.
Pins in the replay records (MBR812_REPLAY.md, MBR817_REPLAY.md, MBR_DIRECT_ANALYTIC_REPLAY.md, REZULTATI.md, PROBOJ.md, primitive/remote-receipt.json) refer to the bytes before the header: `tail -n +17 FILE | sha256sum` gives them back. Line numbers in their logs refer to the sources without the header.

| file | sha256 before | sha256 after |
|---|---|---|
| `research/ideas/abjad_vortex/VortexGRHCoreV1.lean` | `91d426ef0bab9196fba4dca67483dd35bf67344451881e6e3f58ce2818870496` | `cb8bcfa7ec579cd30b5eddbed578d9a8b9c31a2efd2ef8458194d14cf6197bc8` |
| `research/ideas/abjad_vortex/VortexGRHDirichletV1.lean` | `52b95529aa7f4f4efcfa6ea248710f0562eb6b986e3caf8e5425bd91d1d59ae8` | `0cb6291f46246c05ed30ed21f2c296907462f2b2fd0a2ee68ac680b894d742d6` |
| `research/ideas/abjad_vortex/VortexGRHV1.lean` | `783e63fadabae99f8851571f3a0f7bb33799480d04a3a08e34331a567d08a270` | `81b876ff2647cddfb58fdf31d5a59254154f2c619f5da88f61fbe2412b5671e6` |
| `research/ideas/abjad_vortex/VortexHypothesisV1.lean` | `7226af6fb35cac4f7f7d78485ac06c7b4260ae21b0cbd93790fa88ee1d358068` | `4d3365a8bf09364ca06e31d0c92f133de5a9aad39711f9a5282ab041f9699014` |
| `research/ideas/abjad_vortex/VortexMod9V1.lean` | `3177cc759473598278a50303a8e3821432c242a3552b0dc9015df9b61283a51f` | `eb70e8f1612cca9367b209fc4c3f9937bf02dd051d7ff0d69d5b867c543c714a` |
| `research/ideas/abjad_vortex/VortexRHV1.lean` | `3e2585aee46fb51dcbef03e85ad408d8f80b1b53a0e64c44e15012fd1eff053c` | `e56838b91aa98e5f20453428f3bb42cd9028b0f9ec0296c8b905becbb5b54ab4` |
| `research/ideas/abjad_vortex/VortexRodinV1.lean` | `065bd6a3ccbe39f09a34dd6125b428f951c318ae9641cabc9b3b97ba563d64b7` | `f4228b2e92ad063721fea4781bcd7f3836faf194b565b6300a18ba09a7fec1f5` |
| `research/ideas/abjad_vortex/VortexTorsionV1.lean` | `a4e1644ca8f5786064b0f02600c6261350167e9b4a322055bd9b48f4f918e69a` | `12efecd2d6b2cf0b7f33f3a80a773743eef5ed1064d6d83f479a7cd5a5cb52f1` |
| `research/ideas/abjad_vortex/VortexTraceV1.lean` | `3930efc1e3c65ff08e548bc6b386e9e7788e821326a21ed32a006494d568b521` | `0ff76114bb199b9a1c6bd214065bdb7ffd1025719d1c1197d1b8aa3f9550495d` |
| `research/ideas/abjad_vortex/VortexTraceV2.lean` | `e6a9061634eca8acd93f2b9ae09304cf7785636ac31bf9517088a05d7d3142a4` | `01ee1ed96261e8643852fda2504fa625bf406057cadfceca277490cc9bc6bfc3` |
| `research/ideas/bagua_h64/BaguaH64V1.lean` | `cd115f54f5d8c4ffb6104d4423e2e5465335a94c2ff55f705b0f436db496e98c` | `c0348dfef7bbd994ad8a887e75717e4ba7cae7b03736a140e3f33f418856b67b` |
| `research/ideas/mbr/MbrBumpLimit.lean` | `7923588a7d59a5e42a1dc2a0cdd5f7a2d4eccda52c9521fa58420121927dd2f3` | `00bf4dfa9af86daf97a6928f6a118ec0ef178605c1d864ef134af5b4e0929cee` |
| `research/ideas/mbr/MbrBumpWeight.lean` | `9178ac68e186b1b5e7e74ca1d806448294e40a22f81b56255d3132ff60eb27af` | `b59b9bf843307a6da66a0db720584ca0b995def9de29e267f53d9c6133776eff` |
| `research/ideas/mbr/MbrCenteredMean.lean` | `97d3b6ed59d12dae609ddf90c1cff19f6c5a3f028ab28106af8a7e4e2befc7fc` | `73357cd77931b0348a382337a951ad26b04a315f4345d502771bb7f1f3f86e00` |
| `research/ideas/mbr/MbrCenteredMellin.lean` | `2d007329d56a6b46675cb56b5d2e5e4f4ddea9cb735db746d839a1791a4c7767` | `95c43e89944f35a81e8bb2bb0a83e20ccfd51571676afe8178312ebe73e05bbb` |
| `research/ideas/mbr/MbrCenteredPower.lean` | `ba16deb339400bf3bfaa4787cc4576a58e293b3af82d0faf389f8fd0c542229f` | `4d8f3ad73d84af5e00450a2fef3ae38674c88296601cfedaac2fc3b9bb745d0d` |
| `research/ideas/mbr/MbrCenteredResidual.lean` | `bdec6a51f0d6624bdd631f685daa5e69e874e16961cc129a95d14bd7ba60cf1d` | `ca763f154ad3b92530e1348e3e09dfe5148d46b750f59139655f96cea75dd357` |
| `research/ideas/mbr/MbrCenteredTerminal.lean` | `d95cc38ffc14feb1b0485bd39efa96ffb36c0e93c072dd7c1e8a8fff46b7fbf0` | `6856fc14be24340b8f3760111d5073ce4f56d18648765a49fd3e28646b2406ee` |
| `research/ideas/mbr/MbrCenteredTransfer.lean` | `90894c2f1ec5d5d83f1d9141e96d9fefdd7deb0732c71287b9e187fa815e4fe2` | `8f0901e3d4bc8fe6249572e4508aef2e627e453461498a45e7528be71b1f430b` |
| `research/ideas/mbr/MbrChebyshev.lean` | `27c0f9aacbf3696d33a525bb4a26b4a540ede9479149b360d3a7db5eee1117b2` | `872dd9de8422014bda256e3b4e9325138b442923a89d71b33accfd2138d669a3` |
| `research/ideas/mbr/MbrFourier.lean` | `aa9e713c29cdaf426f0aa786f356b8a6bfb1c92739018da5dd268055e4d3a17a` | `8e057a90a04e3ac9ac05a08adbed5d76092e859d6152dd4d8aa3de08403a4a92` |
| `research/ideas/mbr/MbrObstruction.lean` | `ac84b920ea52115115bcf3761b75c7c3ea29476f183b7b5975b5ab4c00a8a6c2` | `da9a69edabb4c4ebe096a4a95666e521fc79378191a6fab2ebbd206640c76c81` |
| `research/ideas/mbr/MbrPeriodic.lean` | `d53f30e1287a089934802e0801d4ba01ad2670a9fd03f7b8f8918949bdffdb4a` | `a5ee5219f18764fd4561e9f6054e30c25b17b279d85e96a3198b928d8206e677` |
| `research/ideas/mbr/MbrPeriodicAsymptotic.lean` | `c0781d2690cafffaddaf3168b85b1fe877c3f5a8ea2f3be80eac4a4c223b3ce3` | `07b3f6f5d3a435484a22f0cf488ba40734e4bba5f56aea9119220764a4932f4d` |
| `research/ideas/mbr/MbrPeriodicSharp.lean` | `9b697a0fd33c14ca1f35e4949a314b9a02c80967e84cc34516b3266aa62687ca` | `ab07512eb276ae2a0264e2dd958dad0c6504d7661d68fb309d285acdf3bc3939` |
| `research/ideas/mbr/MbrPeriodicShells.lean` | `fc1cc36dce07537953eb3c89921fb585adbbdaec1015db725653d6e434f7636c` | `0c1068a5ef5d73b7c3c98c662694e64a0e9ac016803c1f858fa1427832dbd9e7` |
| `research/ideas/mbr/MbrPeriodicUnimodalLimit.lean` | `9946ee69ef3e5072eaaf220c75a98c9c86eb20f3266e37fb2dd388ca76c31c72` | `fd5b9a82462ca26f36cc3e5186732e27cfcf5f8c2f68786f21e89685a97718d8` |
| `research/ideas/mbr/MbrPeriodicWeight.lean` | `8da87230ab83331ba347e260167b483fac8aeae79f92195e01db1773303c3540` | `6560a412e419f98428be4ae2ac5c7845ba9b023753888916fec90243fa0636ed` |
| `research/ideas/mbr/MbrResidualAbelIdentity.lean` | `d72f36ab6af1209f1dfde007030a147cfef63f43f635d95ce2d01d6e9cb53d75` | `423d4e49cf71dfbea95478997ac9736fccd3d6f3337e6b247084e5f7f1e3671a` |
| `research/ideas/mbr/MbrResidualAnalytic.lean` | `c0708e22945aa78c7098836617ba8eddd2d6eeeb500e92dd9189593a59333311` | `fda0faffb5447c8673b1196d029ca36881638ed6a46b3f3299d82b0d0d019a87` |
| `research/ideas/mbr/MbrStep3.lean` | `fea5007060df8c4b3f8a036338383f4e71abff2e2b52bbe673a41db334771be8` | `a8b41ec893c6adb53562ca353e17a1fa96b4ef0446a705ea3e308f94cee1aa5d` |
| `research/ideas/mbr/MbrStep3Sig.lean` | `63c36031e747e54c7112f1e6c157147f336a62f7abdf2f94c57f31caa8075552` | `c6ff1df3391771d7ddf5a68bd933cfa6dc09a61b6b7bd39b5b2b8ed06af0e34a` |
| `research/ideas/mbr/MbrTypeSplit.lean` | `a218272660ae1ef95b63395c0105aa30867c82d2465e58fa90b212129df702ee` | `2afcb14e7459d09462b1999eeb3c1b9133f303b9b64199fc4cab57ade7a38752` |
| `research/ideas/mbr/VortexMobiusResonanceV1.lean` | `0c510dd56b8f4d17e9d7d1f1e9731627db51a34180153dfd7bc0fc594b97e227` | `1d051a193a93bd7b2e1ad4e0dd83e97d95cdc6a7f8a5bd9d6d05de4edef265b1` |
| `research/ideas/mbr/primitive/MbrPrimitive.lean` | `c743ebfecaca1d531163df4e50427da4ed8cada97ae49f029dc4e75ea4d28f21` | `a9fd3e8f46bac2b2f2388fd44912ebeb21a2c13f9810ddcb26da3cf6d8ed2323` |
| `research/ideas/phi_windows_claude/PhiWindowsWideV1.lean` | `59db23461b8ca9b8695cbd31650d7132d4ea9938db5121e2add320b60cc28d90` | `1b2944b28e37b1aa620e5adac646a1e9471e0df50f82a13f2a8484988aa20230` |
| `research/ideas/vrdp/VortexDilationV1.lean` | `a15652d468184b6c1e6cf34839cc6a411240afbea849314244e56f8a7d4fbf1f` | `3f6fce9064b546aca47217a5ff8838ac1e254bc15e813c8eb8bfada00c1f2fc4` |
