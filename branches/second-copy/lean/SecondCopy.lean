/-
What a second copy buys: the upper bounds of Theorem 3, for two copies.

By Lemma 2 of the paper a joint measurement on two copies is a family of positive operators on spin 1, and by Lemma 1 the
sharpness on one copy is the least `c` for which there are vectors `y` with `∑ v·y = 1` and `|∑ ± y| ≤ c`. The two lemmas are
not formalised here. What is proved is the step between them: every `c` of that kind bounds the sharpness `η` on two
copies, by `3/2 c`, and by `√2 c` when the directions and the `y` lie in a plane.
-/
import Mathlib

open Matrix Complex
open scoped ComplexOrder MatrixOrder

namespace SecondCopy

/-- The spin-1 operator `z · J`, in the basis where `(J_a)_{bc} = -i ε_{abc}`. -/
def spin (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -I * z 2, I * z 1; I * z 2, 0, -I * z 0; -I * z 1, I * z 0, 0]

/-- The sign that the outcome `s` gives to one observable. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The vector `∑ ± y`. -/
def signed {ι : Type*} [Fintype ι] (y : ι → Fin 3 → ℝ) (s : ι → Bool) : Fin 3 → ℝ :=
  fun a => ∑ i, sgn (s i) * y i a

/-- A joint measurement on spin 1 of the observables along `v`, with sharpness `η`. -/
structure Joint {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Fin 3 → ℝ) (η : ℝ) where
  G : (ι → Bool) → Matrix (Fin 3) (Fin 3) ℂ
  pos : ∀ s, (G s).PosSemidef
  total : ∑ s, G s = 1
  marginal : ∀ i, ∑ s, ((sgn (s i) : ℝ) : ℂ) • G s = (η : ℂ) • spin (v i)

lemma trace_mul_nonneg {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.le_def.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

lemma trace_spin_mul (a b : Fin 3 → ℝ) :
    (spin a * spin b).trace = ((2 * ∑ k, a k * b k : ℝ) : ℂ) := by
  simp [spin, Matrix.trace, Fin.sum_univ_three]
  ring_nf
  simp [I_sq]

lemma spin_signed {ι : Type*} [Fintype ι] (y : ι → Fin 3 → ℝ) (s : ι → Bool) :
    spin (signed y s) = ∑ i, ((sgn (s i) : ℝ) : ℂ) • spin (y i) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spin, signed, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

/-- Both sides of the estimate: `2η = ∑ tr (G_s (z_s · J))`. -/
lemma two_eta {ι : Type*} [Fintype ι] [DecidableEq ι] {v y : ι → Fin 3 → ℝ} {η : ℝ} (M : Joint v η)
    (hy : ∑ i, ∑ k, v i k * y i k = 1) :
    2 * η = ∑ s, (M.G s * spin (signed y s)).trace.re := by
  have h : ∑ s, (M.G s * spin (signed y s)).trace = ((2 * η : ℝ) : ℂ) := by
    calc ∑ s, (M.G s * spin (signed y s)).trace
        = ∑ i, ((∑ s, ((sgn (s i) : ℝ) : ℂ) • M.G s) * spin (y i)).trace := by
          simp only [spin_signed, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul]
          exact Finset.sum_comm
      _ = ∑ i, (η : ℂ) * ((2 * ∑ k, v i k * y i k : ℝ) : ℂ) := by
          simp only [M.marginal, Matrix.smul_mul, Matrix.trace_smul, trace_spin_mul, smul_eq_mul]
      _ = ((2 * η : ℝ) : ℂ) := by
          rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, hy]
          push_cast; ring
  have := congrArg Complex.re h
  simpa [Complex.re_sum] using this.symm

/-- If `B - z·J` is positive for every outcome, then `2η ≤ tr B`. -/
lemma eta_le {ι : Type*} [Fintype ι] [DecidableEq ι] {v y : ι → Fin 3 → ℝ} {η : ℝ} (M : Joint v η)
    (hy : ∑ i, ∑ k, v i k * y i k = 1) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : ∀ s, (B - spin (signed y s)).PosSemidef) : 2 * η ≤ B.trace.re := by
  have hsum : ∑ s, (M.G s * B).trace.re = B.trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, M.total, Matrix.one_mul]
  rw [two_eta M hy, ← hsum]
  refine Finset.sum_le_sum fun s _ => ?_
  have := trace_mul_nonneg (M.pos s) (hB s)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at this
  linarith

/-- `z·J ≤ c` when `|z| ≤ c`. -/
lemma pos_ball {c : ℝ} (hc : 0 < c) (z : Fin 3 → ℝ) (hz : ∑ k, z k ^ 2 ≤ c ^ 2) :
    ((c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - spin z).PosSemidef := by
  let A := (c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - spin z
  let w : Fin 3 → ℂ := fun k => (z k : ℂ)
  have hd : (0 : ℂ) ≤ ((c ^ 2 - ∑ k, z k ^ 2 : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hz
  have hi : (0 : ℂ) ≤ (((2 * c)⁻¹ : ℝ) : ℂ) := by exact_mod_cast (by positivity : (0:ℝ) ≤ (2 * c)⁻¹)
  have key : A = (((2 * c)⁻¹ : ℝ) : ℂ) • (Aᴴ * A + vecMulVec w (star w)
      + ((c ^ 2 - ∑ k, z k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, w, spin, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply] <;>
      field_simp <;> ring_nf <;> simp [I_sq] <;> ring
  change A.PosSemidef
  rw [key]
  exact (((Matrix.posSemidef_conjTranspose_mul_self A).add (posSemidef_vecMulVec_self_star w)).add
    (Matrix.PosSemidef.one.smul hd)).smul hi

/-- **Theorem 3, general directions.** A second copy gains a factor of at most `3/2`. -/
theorem gain_le {ι : Type*} [Fintype ι] [DecidableEq ι] {v y : ι → Fin 3 → ℝ} {η c : ℝ} (hc : 0 < c)
    (M : Joint v η) (hy : ∑ i, ∑ k, v i k * y i k = 1)
    (hz : ∀ s, ∑ k, signed y s k ^ 2 ≤ c ^ 2) : η ≤ 3 / 2 * c := by
  have h := eta_le M hy ((c : ℂ) • 1) fun s => pos_ball hc _ (hz s)
  simp [Matrix.trace] at h
  linarith

/-- The matrix of `(1 + P₀)/√2`, where `P₀` projects on `J_z = 0`. -/
def tangent : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, 2]

/-- `z·J ≤ c (1 + P₀)/√2` when `z` lies in the plane and `|z| ≤ c`. -/
lemma pos_disc {c : ℝ} (hc : 0 < c) (z : Fin 3 → ℝ) (h2 : z 2 = 0) (hz : ∑ k, z k ^ 2 ≤ c ^ 2) :
    (((c / √2 : ℝ) : ℂ) • tangent - spin z).PosSemidef := by
  set d : ℝ := c / √2 with hd
  have hd0 : 0 < d := by positivity
  have hdd : c ^ 2 = 2 * d ^ 2 := by rw [hd, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hz' : 0 ≤ 2 * d ^ 2 - z 0 ^ 2 - z 1 ^ 2 := by
    rw [Fin.sum_univ_three, h2, hdd] at hz; nlinarith
  let p : Fin 3 → ℂ := ![-(I * z 1), I * z 0, 2 * d]
  let q : Fin 3 → ℂ := ![(z 0 : ℂ), (z 1 : ℂ), 0]
  have h1 : (0 : ℂ) ≤ ((2 * d ^ 2 - z 0 ^ 2 - z 1 ^ 2 : ℝ) : ℂ) := by exact_mod_cast hz'
  have hi : (0 : ℂ) ≤ (((2 * d)⁻¹ : ℝ) : ℂ) := by exact_mod_cast (by positivity : (0:ℝ) ≤ (2 * d)⁻¹)
  have hD : (Matrix.diagonal ![(1 : ℂ), 1, 0]).PosSemidef :=
    Matrix.PosSemidef.diagonal (by intro k; fin_cases k <;> simp)
  have key : ((d : ℂ) • tangent - spin z) = (((2 * d)⁻¹ : ℝ) : ℂ) • (vecMulVec p (star p) + vecMulVec q (star q)
      + ((2 * d ^ 2 - z 0 ^ 2 - z 1 ^ 2 : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), 1, 0]) := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply] <;>
      simp [p, q, spin, tangent, h2] <;>
      field_simp <;> ring_nf <;> (try simp [I_sq])
  rw [key]
  exact (((posSemidef_vecMulVec_self_star p).add (posSemidef_vecMulVec_self_star q)).add (hD.smul h1)).smul hi

/-- **Theorem 3, directions in a plane.** A second copy gains a factor of at most `√2`. -/
theorem gain_le_of_plane {ι : Type*} [Fintype ι] [DecidableEq ι] {v y : ι → Fin 3 → ℝ} {η c : ℝ} (hc : 0 < c)
    (M : Joint v η) (hy : ∑ i, ∑ k, v i k * y i k = 1) (hplane : ∀ i, y i 2 = 0)
    (hz : ∀ s, ∑ k, signed y s k ^ 2 ≤ c ^ 2) : η ≤ √2 * c := by
  have h := eta_le M hy (((c / √2 : ℝ) : ℂ) • tangent) fun s =>
    pos_disc hc _ (by simp [signed, hplane]) (hz s)
  have ht : ((((c / √2 : ℝ) : ℂ) • tangent).trace).re = 4 * (c / √2) := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp [tangent, Matrix.trace, Fin.sum_univ_three]; ring
  rw [ht] at h
  have h2 : c / √2 = √2 * c / 2 := by
    have : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
    field_simp; nlinarith
  rw [h2] at h
  linarith

end SecondCopy
