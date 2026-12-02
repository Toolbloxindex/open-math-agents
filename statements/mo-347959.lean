import Mathlib

/-!
# Approximation by nowhere-vanishing one-forms with bounded Laplacian terms

Source: https://mathoverflow.net/questions/347959 (Asaf Shachar, 2019-12-09; CC BY-SA).
Credit: @Toolbloxindex

For a smooth metric and a smooth one-form on the closed unit disk, the question asks,
“Does there exist a sequence of smooth one-forms $\sigma_n \in \Omega^1(\mathbb{D}^2)$ such that”
the sequence converges to $\sigma$ in $L^2$, every term is nowhere vanishing on the disk,
and the $L^p$ norms of $\delta d\sigma_n$ and $d\delta\sigma_n$ are separately uniformly
bounded for some common $p>1$?

Conventions: The disk is the closed Euclidean unit disk in the real Cartesian plane.
Smooth metric and form coefficients are represented by smooth extensions to the plane.
The metric is symmetric positive definite and the coordinate orientation is $dx\wedge dy$.
We use Mathlib's `ContDiff` for smoothness, `fderiv` and `extDeriv` for differentiation,
and `eLpNorm` for the $L^p$ norm of the pointwise covector length with respect to the
Riemannian volume restricted to the disk. Indices are natural numbers, $p$ is a finite
real exponent, and the two suprema are taken in the extended nonnegative reals.
Vanishing is tested even on the boundary, with no boundary conditions imposed.

Not stated here: The optional closed and coclosed hypothesis, the remarks on elliptic
estimates and perturbations, and the assertion about $W^{1,1}$ approximation.
-/

namespace OMA.S_mo_347959

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

/-- The real Cartesian plane, also used to store the two coefficients of a one-form. -/
abbrev Plane := ℝ × ℝ

/-- The closed Euclidean unit disk, including its boundary circle. -/
def disk : Set Plane := {x | x.1 ^ 2 + x.2 ^ 2 ≤ 1}

/-- The three independent coefficients of an extended smooth Riemannian metric. -/
structure DiskMetric where
  xx : Plane → ℝ
  xy : Plane → ℝ
  yy : Plane → ℝ
  smooth_xx : ContDiff ℝ ∞ xx
  smooth_xy : ContDiff ℝ ∞ xy
  smooth_yy : ContDiff ℝ ∞ yy
  pos_xx : ∀ x, 0 < xx x
  pos_det : ∀ x, 0 < xx x * yy x - xy x ^ 2

/-- The determinant of the metric matrix in Cartesian coordinates. -/
def metricDet (g : DiskMetric) (x : Plane) : ℝ := g.xx x * g.yy x - g.xy x ^ 2

/-- The density of Riemannian volume with respect to Cartesian Lebesgue measure. -/
noncomputable def volumeDensity (g : DiskMetric) (x : Plane) : ℝ :=
  Real.sqrt (metricDet g x)

/-- Riemannian volume on the disk, viewed as a measure on the ambient plane. -/
noncomputable def diskVolume (g : DiskMetric) : Measure Plane :=
  (volume.restrict disk).withDensity (fun x => ENNReal.ofReal (volumeDensity g x))

/-- Apply the inverse metric matrix to the coefficients of a covector. -/
noncomputable def raiseIndex (g : DiskMetric) (x a : Plane) : Plane :=
  ((g.yy x * a.1 - g.xy x * a.2) / metricDet g x,
    (g.xx x * a.2 - g.xy x * a.1) / metricDet g x)

/-- The partial derivative of a scalar function along the first coordinate direction. -/
noncomputable def partialX (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (1, 0)

/-- The partial derivative of a scalar function along the second coordinate direction. -/
noncomputable def partialY (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (0, 1)

/-- The exterior derivative of a scalar function, in the basis `dx, dy`. -/
noncomputable def exteriorDZero (f : Plane → ℝ) (x : Plane) : Plane :=
  (partialX f x, partialY f x)

/-- The coefficient of `dx ∧ dy` in the exterior derivative of a one-form. -/
noncomputable def exteriorDOne (a : Plane → Plane) (x : Plane) : ℝ :=
  let form (y : Plane) :=
    ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
      ((a y).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (a y).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  extDeriv form x ![(1, 0), (0, 1)]

/-- The codifferential of a one-form is minus the Riemannian divergence of its dual vector. -/
noncomputable def codifferentialOne (g : DiskMetric) (a : Plane → Plane) (x : Plane) : ℝ :=
  -(partialX (fun y => volumeDensity g y * (raiseIndex g y (a y)).1) x +
    partialY (fun y => volumeDensity g y * (raiseIndex g y (a y)).2) x) / volumeDensity g x

/-- The codifferential of `b dx ∧ dy`, obtained by applying `-⋆d⋆`. -/
noncomputable def codifferentialTwo (g : DiskMetric) (b : Plane → ℝ) (x : Plane) : Plane :=
  let v := raiseIndex g x (exteriorDZero (fun y => b y / volumeDensity g y) x)
  (volumeDensity g x * v.2, -(volumeDensity g x * v.1))

/-- The extended `L^p` norm of a one-form's pointwise covector length over the disk. -/
noncomputable def formLpNorm (g : DiskMetric) (p : ℝ≥0∞) (a : Plane → Plane) : ℝ≥0∞ :=
  eLpNorm (fun x =>
    let v := raiseIndex g x (a x)
    Real.sqrt ((a x).1 * v.1 + (a x).2 * v.2)) p (diskVolume g)

theorem main :
    ∀ (g : DiskMetric) (σ : Plane → Plane),
      (ContDiff ℝ ∞ σ →
        ∃ σn : ℕ → Plane → Plane,
          (∀ n, ContDiff ℝ ∞ (σn n)) ∧
          Tendsto (fun n => formLpNorm g 2 (fun x => σn n x - σ x)) atTop (𝓝 0) ∧
          (∀ n x, (x ∈ disk → σn n x ≠ 0)) ∧
          ∃ p : ℝ, 1 < p ∧
            (⨆ n, formLpNorm g (ENNReal.ofReal p) (codifferentialTwo g (exteriorDOne (σn n)))) < ⊤ ∧
            (⨆ n, formLpNorm g (ENNReal.ofReal p) (exteriorDZero (codifferentialOne g (σn n)))) < ⊤) := by
  sorry

end OMA.S_mo_347959
