import Mathlib

/-!
# Smooth counterexamples to the Loewner and Carathéodory conjectures

## References

- [L. Alpöge, announcement of the explicit counterexample family](https://x.com/__alpoge__/status/2089971359921156203)
- [M. Ghomi, *Open Problems in Geometry of Curves and Surfaces*, Problems 8.1 and 8.2](https://ghomi.math.gatech.edu/Papers/op.pdf)
- [B. Smyth and F. Xavier, *Eigenvalue Estimates and the Index of Hessian Fields*,
  Bull. London Math. Soc. **33** (2001), 109–112](https://doi.org/10.1112/blms/33.1.109),
  which explicitly states the equivalence between the original principal-foliation formulation
  and the Hessian formulation of Loewner's conjecture.
-/

scoped[EuclideanGeometry] notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open scoped EuclideanGeometry

open Matrix

/-- The standard basis supplies the orientation used by the canonical sphere normal. -/
noncomputable instance Module.orientedEuclideanSpaceFinThree : Module.Oriented ℝ ℝ³ (Fin 3) :=
  ⟨Basis.orientation <| PiLp.basisFun ..⟩

namespace EuclideanHypersurface

/-- The cross product on three-dimensional Euclidean space, as a continuous bilinear map. -/
noncomputable def euclideanCross : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let f :=
    ((crossProduct.comp e.toLinearMap).compl₂ e.toLinearMap).compr₂ e.symm.toLinearMap
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

open Set Metric
open scoped ContDiff EuclideanSpace Manifold RealInnerProductSpace

variable {V E : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first fundamental form induced by an immersion differential. -/
noncomputable def firstFundamentalFormAt (dF : V →L[ℝ] E) : LinearMap.BilinForm ℝ V :=
  LinearMap.BilinForm.comp (innerₗ E) dF.toLinearMap dF.toLinearMap

/-- The second fundamental form with convention `II(v,w) = -⟪dn(v),dF(w)⟫`. -/
noncomputable def secondFundamentalFormAt (dn dF : V →L[ℝ] E) :
    LinearMap.BilinForm ℝ V :=
  -(LinearMap.BilinForm.comp (innerₗ E) dn.toLinearMap dF.toLinearMap)

/-- A point is umbilic when its second fundamental form is a scalar multiple of its first. -/
def IsUmbilic (V E : Type*) [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (dF dn : V →L[ℝ] E) : Prop :=
  ∃ κ : ℝ, secondFundamentalFormAt dn dF = κ • firstFundamentalFormAt dF

/-- The standard coordinate basis of the model tangent space at a point of the unit sphere. -/
noncomputable def sphereTangentBasis (p : sphere (0 : ℝ³) 1) :
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
  (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p).basisAt
    (PiLp.basisFun 2 ℝ (Fin 2)) (FiberBundle.mem_baseSet_trivializationAt' p)

/-- The oriented, unnormalized normal of a map from the unit sphere to three-space. -/
noncomputable def sphereNormalRaw
    (F : sphere (0 : ℝ³) 1 → ℝ³) (p : sphere (0 : ℝ³) 1) : ℝ³ :=
  let b := sphereTangentBasis p
  let dι : TangentSpace (𝓡 2) p →L[ℝ] ℝ³ :=
    mvfderiv (𝓡 2) (fun q : sphere (0 : ℝ³) 1 ↦ (q : ℝ³)) p
  let dF : TangentSpace (𝓡 2) p →L[ℝ] ℝ³ := mvfderiv (𝓡 2) F p
  inner ℝ (euclideanCross (dι (b 0)) (dι (b 1))) (p : ℝ³) •
    euclideanCross (dF (b 0)) (dF (b 1))

-- If `F` is of class C^{k + 1}, then `sphereNormalRaw F` is of class C^k (see Examples.lean file).

/-- The canonical unit normal, oriented by the outward orientation of the domain sphere.
It may point inward on the image if `F` reverses orientation and is zero where its raw normal
vanishes. -/
noncomputable def sphereNormal
    (F : sphere (0 : ℝ³) 1 → ℝ³) (p : sphere (0 : ℝ³) 1) : ℝ³ :=
  NormedSpace.normalize (sphereNormalRaw F p)

end EuclideanHypersurface

open Set Metric
open scoped ContDiff EuclideanSpace Manifold RealInnerProductSpace

namespace LoewnerConjecture

/-- The trace-free Hessian of `f : ℂ → ℝ`, encoded so its argument is twice the principal-line
angle. Its zeros are exactly the points where the Hessian has a repeated eigenvalue. -/
noncomputable def traceFreeHessian (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  let H := iteratedFDeriv ℝ 2 f z
  H ![1, 1] - H ![Complex.I, Complex.I] + 2 * H ![1, Complex.I] * Complex.I

/-- A complex-valued function `q` has an isolated zero at `z` with winding number `m`.

Continuity on the witness ball makes the winding number independent of the sufficiently small
circle; `θ` is an argument lift on one such circle. For a trace-free Hessian, the principal-line
index is `m / 2`. -/
def HasIsolatedZeroIndex (q : ℂ → ℂ) (z : ℂ) (m : ℤ) : Prop :=
  ∃ ε > 0, ContinuousOn q (ball z ε) ∧ q z = 0 ∧ (∀ w, w ≠ z → dist w z < ε → q w ≠ 0) ∧
    ∃ r, 0 < r ∧ r < ε ∧ ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, Complex.exp ((θ t : ℂ) * Complex.I) =
      NormedSpace.normalize (q (z + r * Complex.exp ((t : ℂ) * Complex.I)))) ∧
        θ (2 * Real.pi) - θ 0 = 2 * Real.pi * m

/-- Loewner's conjecture for functions of class `C^k` near an isolated umbilic. The integer `m`
is twice the principal-line index, so the bound `m ≤ 2` says that this index is at most one.

See Ghomi, Problem 8.2; Smyth–Xavier, p. 109, gives the equivalent Hessian formulation used here. -/
def LoewnerConjectureOfClass (k : WithTop ℕ∞) : Prop :=
  ∀ (f : ℂ → ℝ) (z : ℂ) (m : ℤ), ContDiffAt ℝ k f z →
    HasIsolatedZeroIndex (traceFreeHessian f) z m → m ≤ 2

/-- The smooth Loewner conjecture is false: there is a smooth real-valued function on the plane
with an isolated trace-free Hessian zero whose principal-line index is greater than one. -/
theorem loewner_conjecture : False ↔ LoewnerConjectureOfClass ∞ := by
  sorry

end LoewnerConjecture

namespace CaratheodoryConjecture

/-- A `C^(k + 1)` parametrized convex surface. Its canonical normal is `C^k` by
`EuclideanHypersurface.contMDiff_sphereNormal`. -/
def IsConvexSphereOfClass (k : WithTop ℕ∞) (F : sphere (0 : ℝ³) 1 → ℝ³) : Prop :=
  ContMDiff (𝓡 2) (𝓡 3) (k + 1) F ∧
    Topology.IsEmbedding F ∧ (∀ p, Function.Injective (mvfderiv (𝓡 2) F p)) ∧
    ∃ K : ConvexBody ℝ³, (interior (K : Set ℝ³)).Nonempty ∧ range F = frontier (K : Set ℝ³)

/-- Carathéodory's conjecture for `IsConvexSphereOfClass k` surfaces; see Ghomi, Problem 8.1. -/
def CaratheodoryConjectureOfClass (k : WithTop ℕ∞) : Prop :=
  ∀ F : sphere (0 : ℝ³) 1 → ℝ³, IsConvexSphereOfClass k F →
    ∃ p₁ p₂, p₁ ≠ p₂ ∧
      EuclideanHypersurface.IsUmbilic (TangentSpace (𝓡 2) p₁) ℝ³
        (mvfderiv (𝓡 2) F p₁)
        (mvfderiv (𝓡 2) (EuclideanHypersurface.sphereNormal F) p₁) ∧
      EuclideanHypersurface.IsUmbilic (TangentSpace (𝓡 2) p₂) ℝ³
        (mvfderiv (𝓡 2) F p₂)
        (mvfderiv (𝓡 2) (EuclideanHypersurface.sphereNormal F) p₂)

/-- The smooth Carathéodory conjecture is false: there is a smooth convex sphere with fewer than
two distinct umbilics. -/
theorem caratheodory_conjecture : False ↔ CaratheodoryConjectureOfClass ∞ := by
  sorry

end CaratheodoryConjecture
