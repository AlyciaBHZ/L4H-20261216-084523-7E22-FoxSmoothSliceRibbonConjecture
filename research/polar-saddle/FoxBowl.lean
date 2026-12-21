import FoxPolar

open scoped ContDiff RealInnerProductSpace
open Filter Topology

namespace FoxPolar
noncomputable def bowl (x : P) : ℝ := (1 + ‖x‖ ^ 2) / 2

lemma dbowl : fderiv ℝ bowl = (innerSL ℝ : P →L[ℝ] P →L[ℝ] ℝ) := by
  funext x
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)).const_mul (2 : ℝ)⁻¹
  rw [show bowl = fun x : P => (2 : ℝ)⁻¹ * (1 + ‖x‖ ^ 2) from funext (fun y => by simp [bowl,div_eq_mul_inv,mul_comm]),h.fderiv]
  ext y
  simp [two_smul]
  ring

lemma monic : Function.Injective (innerSL ℝ : P →L[ℝ] P →L[ℝ] ℝ) := by
  intro x y e
  have z : (innerSL ℝ : P →L[ℝ] P →L[ℝ] ℝ) (x-y) = 0 := by rw [map_sub,e,sub_self]
  have a : ⟪x-y,x-y⟫ = 0 := by rw [← innerSL_apply_apply, z]; rfl
  exact sub_eq_zero.mp (inner_self_eq_zero.mp a)

lemma unique {x : P} (h : fderiv ℝ bowl x = 0) : x = 0 := by
  apply monic
  rw [map_zero,← dbowl]
  exact h

lemma low : ¬ IsLocalMax bowl 0 := by
  intro h
  have z : ∀ᶠ x in 𝓝[≠] (0 : P), bowl x ≤ bowl 0 :=
    (show ∀ᶠ x in 𝓝 (0 : P), bowl x ≤ bowl 0 from h).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,ne⟩ := (z.and self_mem_nhdsWithin).exists
  have p := norm_pos_iff.mpr (show x ≠ 0 from ne)
  simp only [bowl,norm_zero] at hx
  nlinarith

lemma bowl_smooth : ContDiff ℝ ∞ bowl :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).div_const _

noncomputable def rad (x : P) : ℝ := Real.sqrt (bowl x)

lemma bowl_pos (x : P) : 0 < bowl x := by
  unfold bowl
  positivity

lemma rad_smooth : ContDiff ℝ ∞ rad :=
  bowl_smooth.sqrt (fun x => (bowl_pos x).ne')

lemma rad_sq (x : P) : rad x ^ 2 = bowl x := Real.sq_sqrt (bowl_pos x).le

lemma rad_tangent {x v : P} (h : fderiv ℝ rad x v = 0) : ⟪x,v⟫ = 0 := by
  have dr := (rad_smooth.differentiable (by simp)) x
  have a := (dr.hasFDerivAt.mul dr.hasFDerivAt).fderiv
  rw [show rad * rad = bowl from funext (fun y => by
    rw [Pi.mul_apply,← sq,rad_sq]),dbowl] at a
  rw [← innerSL_apply_apply,a]
  simp [h]

theorem circular {u : P → E} (smooth : ContDiff ℝ ∞ u)
    (unit : ∀ x, ‖u x‖ = 1)
    (sep : ∀ x ∈ Metric.closedBall (0 : P) 1, ∀ y ∈ Metric.closedBall (0 : P) 1,
      ‖x‖ = ‖y‖ → u x = u y → x = y)
    (imm : ∀ x, ‖x‖ ≤ 1 → ∀ v, ⟪x,v⟫ = 0 → fderiv ℝ u x v = 0 → v = 0) :
    ∃ g, bounds37129 (u '' Metric.sphere 0 1) g ∧ ribbon37129 g := by
  apply lift (u := u) (r := rad) _ bowl rad_sq
  · intro x hx e
    simp [unique e] at hx
  · intro x _ e
    rw [unique e,dbowl]
    exact ⟨by rw [ContinuousLinearMap.fderiv]; exact monic,low⟩
  · refine ⟨smooth,rad_smooth,unit,fun x => Real.sqrt_pos.2 (bowl_pos x),
      ?_,?_,rfl,?_,fun x h v hv => imm x h v (rad_tangent hv)⟩
    · intro x hx
      norm_num [rad,bowl,hx]
    · intro x hx
      have e := rad_sq x
      unfold bowl at e
      nlinarith [norm_nonneg x]
    · intro x hx y hy e
      apply sep x hx y hy
      have a := rad_sq x
      have b := rad_sq y
      rw [e] at a
      unfold bowl at a b
      nlinarith [norm_nonneg x,norm_nonneg y]

#print axioms circular

end FoxPolar
