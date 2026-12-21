import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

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
namespace FoxPolar
abbrev P := Plane37129
abbrev E := Space37129

structure Data (K : Set E) (u : P → E) (r : P → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  radius : ContDiff ℝ ∞ r
  unit : ∀ x, ‖u x‖ = 1
  pos : ∀ x, 0 < r x
  edge : ∀ x, ‖x‖ = 1 → r x = 1
  inside : ∀ x, ‖x‖ < 1 → r x < 1
  knot : u '' Metric.sphere 0 1 = K
  separate : ∀ x ∈ Metric.closedBall (0 : P) 1, ∀ y ∈ Metric.closedBall (0 : P) 1,
    r x = r y → u x = u y → x = y
  regular : ∀ x, ‖x‖ ≤ 1 → ∀ v, fderiv ℝ r x v = 0 → fderiv ℝ u x v = 0 → v = 0

variable {K : Set E} {u : P → E} {r : P → ℝ}

theorem lift (d : Data K u r) (h : P → ℝ) (he : ∀ x, r x ^ 2 = h x)
    (edge : ∀ x, ‖x‖ = 1 → fderiv ℝ h x ≠ 0)
    (morse : ∀ x, ‖x‖ < 1 → fderiv ℝ h x = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ h) x) ∧ ¬ IsLocalMax h x) :
    ∃ g, bounds37129 K g ∧ ribbon37129 g := by
  let g := fun x => r x • u x
  have sg : ContDiff ℝ ∞ g := d.radius.smul d.smooth
  have norm (x : P) : ‖g x‖ = r x := by
    simp only [g,norm_smul,d.unit,Real.norm_eq_abs,abs_of_pos (d.pos x),mul_one]
  have ht : height37129 g = h := by
    funext x
    rw [height37129,norm,he]
  refine ⟨g, ⟨sg, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy eq
    have re : r x = r y := by rw [← norm,← norm,eq]
    apply d.separate x hx y hy re
    change r x • u x = r y • u y at eq
    rw [← re] at eq
    exact smul_right_injective E (d.pos x).ne' eq
  · intro x hx
    have dg := (sg.differentiable (by simp)) x
    have dr := (d.radius.differentiable (by simp)) x
    have du := (d.smooth.differentiable (by simp)) x
    have nz : g x ≠ 0 := norm_pos_iff.mp (by rw [norm]; exact d.pos x)
    have rn : r = (fun y : E => ‖y‖) ∘ g := by funext y; exact (norm y).symm
    have rd : fderiv ℝ r x = (fderiv ℝ (fun y : E => ‖y‖) (g x)).comp (fderiv ℝ g x) := by
      conv => lhs; rw [rn]
      exact fderiv_comp x (contDiffAt_norm ℝ nz |>.differentiableAt one_ne_zero) dg
    suffices ker : ∀ v, fderiv ℝ g x v = 0 → v = 0 by
      intro v w e
      exact sub_eq_zero.mp (ker (v-w) (by rw [map_sub,e,sub_self]))
    intro v hv
    have z : fderiv ℝ r x v = 0 := by rw [rd,ContinuousLinearMap.comp_apply,hv,map_zero]
    apply d.regular x hx v z
    have b := congrArg (fun L : P →L[ℝ] E => L v) (dr.hasFDerivAt.smul du.hasFDerivAt).fderiv
    change fderiv ℝ g x v = _ at b
    rw [hv] at b
    apply smul_right_injective E (d.pos x).ne'
    simpa [z] using b.symm
  · intro x hx
    rw [norm]
    exact d.inside x hx
  · intro x hx
    rw [norm,ht]
    exact ⟨d.edge x hx,edge x hx⟩
  · rw [← d.knot]
    apply Set.EqOn.image_eq
    intro x hx
    have e : ‖x‖ = 1 := by simpa using hx
    simp only [g,d.edge x e,one_smul]
  · unfold ribbon37129
    rw [ht]
    exact morse

end FoxPolar
