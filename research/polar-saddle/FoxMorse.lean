import FoxSaddle
open scoped ContDiff
open Filter Topology
namespace FoxPolar
variable {p : P}

lemma critical (e : fderiv ℝ saddle p = 0) :
    Y p = 0 ∧ (X p = 0 ∨ 4 * X p ^ 2 = 1) := by
  rw [ds] at e
  have a := DFunLike.congr_fun e (axis 1 0)
  have b := DFunLike.congr_fun e (axis 0 1)
  simp only [add_apply,smul_apply,ax,ay,
    smul_eq_mul,mul_zero,mul_one,add_zero,zero_add,zero_apply] at a b
  have y : Y p = 0 := (mul_eq_zero.mp b).resolve_right (by nlinarith [sq_nonneg (X p)])
  unfold A at a
  rw [y] at a
  exact ⟨y,(mul_eq_zero.mp a).imp_right (fun _ => by nlinarith)⟩

lemma away (hp : ‖p‖ = 1) : fderiv ℝ saddle p ≠ 0 := by
  intro e
  obtain ⟨y,x⟩ := critical e
  have a := norm2 p
  rcases x with x|x <;> nlinarith

lemma hess (e : fderiv ℝ saddle p = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ saddle) p) := by
  obtain ⟨y,x⟩ := critical e
  have da : DifferentiableAt ℝ A p := by unfold A; fun_prop
  have db : DifferentiableAt ℝ B p := by unfold B; fun_prop
  have d := ((da.hasFDerivAt.smul_const X).add (db.hasFDerivAt.smul_const Y)).fderiv
  change fderiv ℝ (fun q => A q • X + B q • Y) p = _ at d
  rw [ds]
  intro v w eq
  have ev (u : P) := DFunLike.congr_fun eq u
  have c := ev (axis 1 0)
  have b := ev (axis 0 1)
  rw [d] at c b
  simp [dsA,dsB,y] at c b
  have h1 : X v = X w := c.resolve_right (by
    rcases x with x|x
    · norm_num [x]
    · linarith)
  have h2 : Y v = Y w := b.resolve_right (by positivity)
  ext i
  fin_cases i
  · exact h1
  · exact h2

lemma noPeak (e : fderiv ℝ saddle p = 0) : ¬ IsLocalMax saddle p := by
  intro h
  have y := (critical e).1
  have t : Tendsto (fun a : ℝ => p + a • axis 0 1) (𝓝[≠] 0) (𝓝 p) := by
    have c : Continuous (fun a : ℝ => p + a • axis 0 1) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have ev : ∀ᶠ a in 𝓝[≠] (0:ℝ), saddle (p + a • axis 0 1) ≤ saddle p := t.eventually h
  obtain ⟨a,ha,na⟩ := (ev.and self_mem_nhdsWithin).exists
  have pos := sq_pos_of_ne_zero (show a ≠ 0 from na)
  simp [saddle,y] at ha
  nlinarith [sq_nonneg (X p*a)]
end FoxPolar
