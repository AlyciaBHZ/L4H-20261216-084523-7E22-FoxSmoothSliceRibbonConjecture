import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped ContDiff

abbrev Plane37129 := EuclideanSpace ℝ (Fin 2)
abbrev Space37129 := EuclideanSpace ℝ (Fin 4)

noncomputable def height37129 (f : Plane37129 → Space37129) (x : Plane37129) : ℝ :=
  ‖f x‖ ^ 2

def bounds37129 (K : Set Space37129) (f : Plane37129 → Space37129) : Prop :=
  ContDiff ℝ ∞ f ∧
  Set.InjOn f (Metric.closedBall 0 1) ∧
  (∀ x, ‖x‖ ≤ 1 → Function.Injective (fderiv ℝ f x)) ∧
  (∀ x, ‖x‖ < 1 → ‖f x‖ < 1) ∧
  (∀ x, ‖x‖ = 1 → ‖f x‖ = 1 ∧ fderiv ℝ (height37129 f) x ≠ 0) ∧
  f '' (Metric.sphere 0 1) = K

def ribbon37129 (f : Plane37129 → Space37129) : Prop :=
  ∀ x, ‖x‖ < 1 → fderiv ℝ (height37129 f) x = 0 →
    Function.Injective (fderiv ℝ (fderiv ℝ (height37129 f)) x) ∧
    ¬ IsLocalMax (height37129 f) x

def wishpool_target_prop : Prop :=
  ∀ K : Set Space37129, (∃ f, bounds37129 K f) →
    ∃ g, bounds37129 K g ∧ ribbon37129 g