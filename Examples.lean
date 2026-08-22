/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Solution

/-!
# Examples for the Carathéodory--Loewner formalization

These examples restate a small selection of the geometry API proved in `Solution.lean`, contrast
the umbilic round sphere with a non-umbilic ellipsoid point, and evaluate the canonical normal of
the standard sphere inclusion at the three positive coordinate axes.
-/

open Metric
open scoped ContDiff EuclideanGeometry EuclideanSpace Manifold RealInnerProductSpace

namespace CaratheodoryLoewnerExamples

open EuclideanHypersurface

example (a : ℝ³) : euclideanCross a a = 0 :=
  euclideanCross_self a

example {V E : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (dF dn : V →L[ℝ] E) (c : ℝ)
    (h : dn = c • dF) : IsUmbilic V E dF dn :=
  isUmbilic_of_normal_deriv_eq_smul dF dn c h

example (F : sphere (0 : ℝ³) 1 → ℝ³) (p : sphere (0 : ℝ³) 1) (v : TangentSpace (𝓡 2) p) :
    inner ℝ (sphereNormal F p) (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) F p v) = 0 :=
  inner_sphereNormal_mfderiv F p v

example (F : sphere (0 : ℝ³) 1 → ℝ³) (p : sphere (0 : ℝ³) 1) :
    sphereNormal F p ≠ 0 ↔ Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) F p) :=
  sphereNormal_ne_zero_iff F p

example {m : WithTop ℕ∞} (F : sphere (0 : ℝ³) 1 → ℝ³)
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ³) (m + 1) F)
    (himm : ∀ p, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) F p)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ³) m (sphereNormal F) :=
  contMDiff_sphereNormal F hF himm

example : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ³) ∞ (sphereNormal Subtype.val) := by
  apply contMDiff_sphereNormal _ _ mfderiv_coe_sphere_injective
  simpa using (contMDiff_coe_sphere (n := 2) (m := ∞))

example (p : sphere (0 : ℝ³) 1) :
    IsUmbilic (TangentSpace (𝓡 2) p) ℝ³
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) Subtype.val p)
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ³) (sphereNormal Subtype.val) p) := by
  apply isUmbilic_of_normal_deriv_eq_smul _ _ 1
  simp only [one_smul]
  apply mfderiv_congr
  funext q
  exact sphereNormal_inclusion q

/- These are the differentials at the north pole of the local parametrization
`(x, y) ↦ (x, y, √(1 - x² - y² / 4))` of the ellipsoid `x² + y² / 4 + z² = 1`
and of its outward unit normal. -/
private noncomputable def ellipsoidDifferential :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ³ :=
  ((!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ).toEuclideanLin).toContinuousLinearMap

private noncomputable def ellipsoidNormalDifferential :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ³ :=
  ((!![1, 0; 0, 1 / 4; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ).toEuclideanLin).toContinuousLinearMap

example :
    ¬IsUmbilic (EuclideanSpace ℝ (Fin 2)) ℝ³
      ellipsoidDifferential ellipsoidNormalDifferential := by
  rintro ⟨κ, hκ⟩
  have hFirstAxis := congrArg
    (fun B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      B !₂[1, 0] !₂[1, 0]) hκ
  have hSecondAxis := congrArg
    (fun B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      B !₂[0, 1] !₂[0, 1]) hκ
  norm_num [ellipsoidDifferential, ellipsoidNormalDifferential,
    Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_eq, dotProduct, Fin.sum_univ_succ] at hFirstAxis hSecondAxis
  linarith


private def positiveAxis0 : sphere (0 : ℝ³) 1 :=
  ⟨!₂[1, 0, 0], by norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩

private def positiveAxis1 : sphere (0 : ℝ³) 1 :=
  ⟨!₂[0, 1, 0], by norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩

private def positiveAxis2 : sphere (0 : ℝ³) 1 :=
  ⟨!₂[0, 0, 1], by norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩

example : sphereNormal Subtype.val positiveAxis0 = !₂[1, 0, 0] := by
  simp [positiveAxis0]

example : sphereNormal Subtype.val positiveAxis1 = !₂[0, 1, 0] := by
  simp [positiveAxis1]

example : sphereNormal Subtype.val positiveAxis2 = !₂[0, 0, 1] := by
  simp [positiveAxis2]

end CaratheodoryLoewnerExamples
