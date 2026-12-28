# triangle-coefficient-stability-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Coefficient Stability and Limit Laws for Depth-2 Colored Interlacing Triangles* (Concept DOI `10.5281/zenodo.22649479`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `TriangleCoefficientStability.VerifyRoot`
- **Audited endpoints** (`TriangleCoefficientStability/AxiomAudit.lean`):
  - `Proofs.TriangleCoefficientStability.TC_ASM.tc_thm_stability`
  - `Proofs.TriangleCoefficientStability.TC_ASM.tc_cor_cumulants`
  - `Proofs.TriangleCoefficientStability.TC_ASM.tc_cor_binomial`
  - `Proofs.TriangleCoefficientStability.TC_ASM.tc_thm_identity`
  - `Proofs.TriangleCoefficientStability.TC_ASM.tc_prop_spatial`
  - `Proofs.TriangleCoefficientStability.TC_ASM.tc_cor_logconcavity`
  - `Proofs.TriangleCoefficientStability.TC_ASM.tc_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
