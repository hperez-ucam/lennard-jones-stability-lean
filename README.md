# Lennard-Jones energy per particle in three dimensions: a Lean 4 proof

For `V(r) = r⁻¹² − 2r⁻⁶` (minimum −1 at r = 1) and any `N` distinct points of ℝ³, counting each pair once:

**Σ V(|xᵢ − xⱼ|) ≥ −9.1773 · N**

The best published constant we know of is −14.316 (Yuhjtman, 2015). The hexagonal close-packed crystal attains −8.6111 per particle and the face-centred cubic one −8.6102 (numerical lattice sums).

The statement to read is `lennard_jones_stability` in [LJStability/Audit.lean](LJStability/Audit.lean). It uses Mathlib notions only. The written proof is in [paper.pdf](paper.pdf).

## Check it

```bash
lake exe cache get
lake build
```

The build prints the axioms of the main theorem: `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` and no `native_decide`.

## Files

| File | Content |
|---|---|
| `Radial.lean` | Fourier transform of a radial function in ℝ³ |
| `Poly.lean` | Positivity test for integer polynomials, with its correctness proof |
| `Data.lean`, `Cert.lean` | The certificate and its check by the Lean kernel |
| `Moments.lean` | The integrals of κⁿ e^(−κ) sin(rκ) |
| `Stability.lean` | Positive definiteness and the main theorem |
| `certificate/` | The rational certificate and the script that turns it into integers |

## Credit

The method is the linear programming bound of Cohn–Elkies and Cohn–Kumar. M. J. Colbrook used it in October 2026 for the planar Lennard-Jones potential ([doi:10.5281/zenodo.23835693](https://doi.org/10.5281/zenodo.23835693)), where he obtained the exact constant.

The exploration was conceived and directed by Horacio Pérez-Sánchez (BIO-HPC, UCAM Universidad Católica de Murcia). Claude (Anthropic) proposed the bound and the method, computed the certificate and wrote the Lean proof under that direction. The work has not been peer reviewed.

## License

Code: MIT ([LICENSE](LICENSE)). `paper.pdf` and `paper.tex`: CC BY 4.0.
