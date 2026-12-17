# Verification on 17 December 2026

Lean 4.31.0 elaborated the 9 proof modules in `SniepRepeatedPair/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`SniepRepeatedPair.lean`](SniepRepeatedPair.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 35 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
22213d3cc1f301436dce5129232dc875474fe19e4831f285fd5b8816baa76eb3  CheckAxioms.lean
d28058f32e499b227770c29fd9d3a5738d04df41e759dcd3ab1c51e5970f61c0  SniepRepeatedPair.lean
59e3c75fcfea27d4681a1f3010b8ebb0b547b435b05959cc85c970707c25aeb8  SniepRepeatedPair/CurvedArc.lean
eb2bd8a8766ffdacf4e8723f2b953f9f5d0a9df9ec9c61f8690844a3b53733d4  SniepRepeatedPair/CycleObstruction.lean
51ced0226871eb30687257df5b1e74963a1fce39232a505494e18135a43f902d  SniepRepeatedPair/Defs.lean
e39546b50041fcaecad89e2b837fd04a45be1984f75807e05d330493d22a0064  SniepRepeatedPair/Examples.lean
b00ad90fcb879ca8ba91ab936962039638cc467e1a258de5650fdfc19ff92054  SniepRepeatedPair/HSupport.lean
847cc091f5d041b5391dedacf68c5338b5a8012823dafced6a2c4097ceca9ef5  SniepRepeatedPair/MatrixBasics.lean
8257f0887b200ab6f0e198516a52f6fe65c75e05dae592d4ed1df1b0b34f0311  SniepRepeatedPair/SpectralAlgebra.lean
284b78f05a569da7d764b3a58993746e7a6c4b6b52a3319cdb093077b48a08f0  SniepRepeatedPair/Sufficiency.lean
7dc81258c1584d0a316dc0e831cf71e08dfaf6bf3e539897b016b92bc80d932a  SniepRepeatedPair/SupportReduction.lean
447a345e979408849235a7f27f73bf212260bbd98702ceeba139a773cadd43f3  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
