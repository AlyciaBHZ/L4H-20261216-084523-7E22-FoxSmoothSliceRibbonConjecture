import FoxPolar
import Mathlib.Tactic.FunProp
open scoped ContDiff
namespace FoxPolar
noncomputable section

def X : P →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
def Y : P →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
def axis (a b : ℝ) : P := !₂[a,b]

@[simp] lemma ax (a b : ℝ) : X (axis a b) = a := rfl
@[simp] lemma ay (a b : ℝ) : Y (axis a b) = b := rfl
lemma norm2 (p : P) : ‖p‖ ^ 2 = X p ^ 2 + Y p ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [X,Y,sq_abs]

def saddle (p : P) : ℝ := 1 - (1-X p*X p-Y p*Y p) * (1+2*(X p*X p)) * (2:ℝ)⁻¹
def A (p : P) : ℝ := X p * (4*(X p*X p)+2*(Y p*Y p)-1)
def B (p : P) : ℝ := Y p * (1+2*(X p*X p))
lemma ds : fderiv ℝ saddle = fun p => A p • X + B p • Y := by
  funext p
  have dx := X.hasFDerivAt (x := p)
  have dy := Y.hasFDerivAt (x := p)
  have xx := dx.mul dx
  have yy := dy.mul dy
  have h := ((((xx.const_sub 1).sub yy).mul ((xx.const_mul 2).const_add 1)).mul_const
    ((2:ℝ)⁻¹)).const_sub 1 |>.fderiv
  change fderiv ℝ saddle p = _ at h
  rw [h]
  ext v
  simp [A,B]
  ring

lemma dsA (p v : P) : fderiv ℝ A p v =
    (12*X p^2+2*Y p^2-1)*X v + 4*X p*Y p*Y v := by
  have dx := X.hasFDerivAt (x := p)
  have dy := Y.hasFDerivAt (x := p)
  have h := (dx.mul ((((dx.mul dx).const_mul 4).add
    ((dy.mul dy).const_mul 2)).sub_const 1)).fderiv
  change fderiv ℝ A p = _ at h
  rw [h]
  simp
  ring

lemma dsB (p v : P) : fderiv ℝ B p v =
    (1+2*X p^2)*Y v + 4*X p*Y p*X v := by
  have dx := X.hasFDerivAt (x := p)
  have dy := Y.hasFDerivAt (x := p)
  have h := (dy.mul (((dx.mul dx).const_mul 2).const_add 1)).fderiv
  change fderiv ℝ B p = _ at h
  rw [h]
  simp
  ring

end
end FoxPolar
