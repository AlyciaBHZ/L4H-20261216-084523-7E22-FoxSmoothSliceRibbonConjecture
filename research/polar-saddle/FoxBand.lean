import FoxMorse
open scoped ContDiff
namespace FoxPolar
noncomputable section

def band (p : P) : ℝ := Real.sqrt (saddle p)

lemma positive (p : P) : 0 < saddle p := by
  unfold saddle
  nlinarith [sq_nonneg (X p*X p-1/4),sq_nonneg (Y p),sq_nonneg (X p*Y p)]

lemma band_sq (p : P) : band p ^ 2 = saddle p := Real.sq_sqrt (positive p).le

lemma band_smooth : ContDiff ℝ ∞ band := by
  have s : ContDiff ℝ ∞ saddle := by unfold saddle; fun_prop
  exact s.sqrt (fun p => (positive p).ne')

lemma band_tangent {p v : P} (hv : fderiv ℝ band p v = 0) :
    A p * X v + B p * Y v = 0 := by
  have d := (band_smooth.differentiable (by simp)) p
  have a := (d.hasFDerivAt.mul d.hasFDerivAt).fderiv
  rw [show band * band = saddle from funext (fun q => by
    rw [Pi.mul_apply,← sq,band_sq]),ds] at a
  have z := DFunLike.congr_fun a v
  simpa [hv] using z

lemma band_edge (p : P) (hp : ‖p‖ = 1) : band p = 1 := by
  have b : 1 - X p * X p - Y p * Y p = 0 := by nlinarith [norm2 p]
  simp [band,saddle,b]

lemma band_inside (p : P) (hp : ‖p‖ < 1) : band p < 1 := by
  have b : 0 < 1 - X p * X p - Y p * Y p := by nlinarith [norm2 p,norm_nonneg p]
  have c : 0 < 1+2*(X p * X p) := by nlinarith [sq_nonneg (X p)]
  have e := band_sq p
  unfold saddle at e
  nlinarith [mul_pos b c]

theorem oneBand {u : P → E} (smooth : ContDiff ℝ ∞ u)
    (unit : ∀ x, ‖u x‖ = 1)
    (sep : ∀ x ∈ Metric.closedBall (0 : P) 1, ∀ y ∈ Metric.closedBall (0 : P) 1,
      saddle x = saddle y → u x = u y → x = y)
    (imm : ∀ x, ‖x‖ ≤ 1 → ∀ v, A x * X v + B x * Y v = 0 →
      fderiv ℝ u x v = 0 → v = 0) :
    ∃ g, bounds37129 (u '' Metric.sphere 0 1) g ∧ ribbon37129 g := by
  apply lift (u := u) (r := band) _ saddle band_sq
  · exact fun _ hp => away hp
  · exact fun _ _ e => ⟨hess e,noPeak e⟩
  · refine ⟨smooth,band_smooth,unit,fun p => Real.sqrt_pos.2 (positive p),
      band_edge,band_inside,rfl,?_,fun _ h v hv => imm _ h v (band_tangent hv)⟩
    intro x hx y hy e
    apply sep x hx y hy
    rw [← band_sq,← band_sq,e]

#print axioms oneBand

end
end FoxPolar
