/-
What a second copy buys: Lemma 1, Lemma 2 for two copies, and Theorem 3 for two copies.

`OneCopy v η` and `TwoCopies v η` are joint measurements of the qubit observables along `v`, with sharpness `η`, on one copy
and on two identical copies of an unknown state. `eta₁ v` and `eta₂ v` are the largest such `η`. The main results are at the end:
`second_copy` (`eta₁ ≤ eta₂ ≤ 3/2 eta₁`) and `second_copy_of_plane` (`eta₂ ≤ √2 eta₁`), by way of `lemma_one` and `lemma_two`.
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



/-! ### Signs -/

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

section Signs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The opposite outcome. -/
def opp : (ι → Bool) ≃ (ι → Bool) where
  toFun s i := !s i
  invFun s i := !s i
  left_inv s := by simp
  right_inv s := by simp

/-- Flipping the answer to one observable. -/
def flip (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun s := Function.update s i (!s i)
  invFun s := Function.update s i (!s i)
  left_inv s := by simp
  right_inv s := by simp

lemma sum_sgn (i : ι) : ∑ s : ι → Bool, sgn (s i) = 0 := by
  have h := Equiv.sum_comp (flip i) fun s => sgn (s i)
  simp only [flip, Equiv.coe_fn_mk, Function.update_self, sgn_not, Finset.sum_neg_distrib] at h
  linarith

lemma sum_sgn_mul (i j : ι) :
    ∑ s : ι → Bool, sgn (s i) * sgn (s j) = if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h; simp [sgn_sq]
  · have h' := Equiv.sum_comp (flip i) fun s => sgn (s i) * sgn (s j)
    simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (Ne.symm h), sgn_not,
      neg_mul, Finset.sum_neg_distrib] at h'
    linarith

/-- The vectors are recovered from their signed sums. -/
lemma sum_sgn_signed (y : ι → Fin 3 → ℝ) (i : ι) (k : Fin 3) :
    ∑ s : ι → Bool, sgn (s i) * signed y s k = Fintype.card (ι → Bool) * y i k := by
  simp only [signed, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_sgn_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Signs

/-- `|a + b|² ≤ (p + q)²` when `|a| ≤ p` and `|b| ≤ q`. -/
lemma sq_add_le {a b : Fin 3 → ℝ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : ∑ k, a k ^ 2 ≤ p ^ 2)
    (hb : ∑ k, b k ^ 2 ≤ q ^ 2) : ∑ k, (a k + b k) ^ 2 ≤ (p + q) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h1 : (∑ k, a k * b k) ^ 2 ≤ (p * q) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg p))
  have h2 : ∑ k, a k * b k ≤ p * q := abs_le_of_sq_le_sq' h1 (mul_nonneg hp hq) |>.2
  have h3 : ∑ k, (a k + b k) ^ 2 = ∑ k, a k ^ 2 + 2 * ∑ k, a k * b k + ∑ k, b k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h3]; nlinarith

/-! ### One qubit -/

/-- The observable `z · σ`. -/
def pauli (z : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(z 2 : ℂ), z 0 - I * z 1; z 0 + I * z 1, -z 2]

/-- `g + m·σ`. -/
def effect (g : ℝ) (m : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (g : ℂ) • 1 + pauli m

lemma effect_pos {g : ℝ} (hg : 0 ≤ g) (m : Fin 3 → ℝ) (hm : ∑ k, m k ^ 2 ≤ g ^ 2) : (effect g m).PosSemidef := by
  rcases hg.eq_or_lt with rfl | hg
  · have h : ∀ k, m k = 0 := fun k => by
      have := Finset.single_le_sum (f := fun k => m k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by simpa using this.trans hm) (sq_nonneg _))
    have : effect 0 m = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [effect, pauli, h]
    rw [this]; exact Matrix.PosSemidef.zero
  · have hd : (0 : ℂ) ≤ ((g ^ 2 - ∑ k, m k ^ 2 : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hm
    have hi : (0 : ℂ) ≤ (((2 * g)⁻¹ : ℝ) : ℂ) := by exact_mod_cast (by positivity : (0:ℝ) ≤ (2 * g)⁻¹)
    have key : effect g m = (((2 * g)⁻¹ : ℝ) : ℂ) • ((effect g m)ᴴ * effect g m
        + ((g ^ 2 - ∑ k, m k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [effect, pauli, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
        field_simp <;> ring_nf <;> (try simp [I_sq]) <;> (try ring)
    rw [key]
    exact ((Matrix.posSemidef_conjTranspose_mul_self _).add (Matrix.PosSemidef.one.smul hd)).smul hi

/-- The state with Bloch vector `r`. -/
noncomputable def state (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := effect (1 / 2) fun k => r k / 2

lemma state_pos {r : Fin 3 → ℝ} (hr : ∑ k, r k ^ 2 ≤ 1) : (state r).PosSemidef := by
  refine effect_pos (by norm_num) _ ?_
  simp only [div_pow, ← Finset.sum_div]; linarith

lemma state_trace (r : Fin 3 → ℝ) : (state r).trace = 1 := by
  simp [state, effect, pauli, Matrix.trace, Fin.sum_univ_two]; ring

section Copies
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A joint measurement, on one copy, of the observables along `v` with sharpness `η`. -/
structure OneCopy (v : ι → Fin 3 → ℝ) (η : ℝ) where
  G : (ι → Bool) → Matrix (Fin 2) (Fin 2) ℂ
  pos : ∀ s, (G s).PosSemidef
  total : ∑ s, G s = 1
  marginal : ∀ i, ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
    ∑ s, ((sgn (s i) : ℝ) : ℂ) * (G s * ρ).trace = η * (ρ * pauli (v i)).trace

open scoped Kronecker in
/-- A joint measurement, on two identical copies, of the observables along `v` with sharpness `η`. -/
structure TwoCopies (v : ι → Fin 3 → ℝ) (η : ℝ) where
  G : (ι → Bool) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  pos : ∀ s, (G s).PosSemidef
  total : ∑ s, G s = 1
  marginal : ∀ i, ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
    ∑ s, ((sgn (s i) : ℝ) : ℂ) * (G s * (ρ ⊗ₖ ρ)).trace = η * (ρ * pauli (v i)).trace

/-- The largest sharpness on one copy. -/
noncomputable def eta₁ (v : ι → Fin 3 → ℝ) : ℝ := sSup {η | Nonempty (OneCopy v η)}

/-- The largest sharpness on two copies. -/
noncomputable def eta₂ (v : ι → Fin 3 → ℝ) : ℝ := sSup {η | Nonempty (TwoCopies v η)}

/-- An operator on a qubit is known from its expectations. -/
lemma eq_of_states {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ r : Fin 3 → ℝ, ∑ k, r k ^ 2 ≤ 1 → (A * state r).trace = (B * state r).trace) : A = B := by
  have h0 := h ![0, 0, 0] (by simp [Fin.sum_univ_three])
  have h1 := h ![1, 0, 0] (by simp [Fin.sum_univ_three])
  have h2 := h ![0, 1, 0] (by simp [Fin.sum_univ_three])
  have h3 := h ![0, 0, 1] (by simp [Fin.sum_univ_three])
  simp [state, effect, pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h0 h1 h2 h3
  ext a b
  fin_cases a <;> fin_cases b <;> simp
  · linear_combination h3
  · linear_combination (h1 - h0) - I * (h2 - h0) + (1 / 2) * (A 0 1 - A 1 0 - B 0 1 + B 1 0) * (I_sq)
  · linear_combination (h1 - h0) + I * (h2 - h0) - (1 / 2) * (A 0 1 - A 1 0 - B 0 1 + B 1 0) * (I_sq)
  · linear_combination 2 * h0 - h3

lemma OneCopy.operator {v : ι → Fin 3 → ℝ} {η : ℝ} (M : OneCopy v η) (i : ι) :
    ∑ s, ((sgn (s i) : ℝ) : ℂ) • M.G s = (η : ℂ) • pauli (v i) := by
  refine eq_of_states fun r hr => ?_
  rw [Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [M.marginal i _ (state_pos hr) (state_trace r), Matrix.trace_mul_comm]

lemma trace_mul_nonneg₂ {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.le_def.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

omit [DecidableEq ι] in
lemma pauli_signed (y : ι → Fin 3 → ℝ) (s : ι → Bool) :
    pauli (signed y s) = ∑ i, ((sgn (s i) : ℝ) : ℂ) • pauli (y i) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauli, signed, Matrix.sum_apply, Finset.mul_sum, mul_left_comm, mul_add, mul_sub, Finset.sum_add_distrib]

lemma trace_pauli_mul (a b : Fin 3 → ℝ) : (pauli a * pauli b).trace = ((2 * ∑ k, a k * b k : ℝ) : ℂ) := by
  simp [pauli, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
  ring_nf
  simp [I_sq]
  try ring

/-- The easy half of Lemma 1. -/
lemma OneCopy.le {v y : ι → Fin 3 → ℝ} {η c : ℝ} (M : OneCopy v η) (hc : 0 ≤ c)
    (hy : ∑ i, ∑ k, v i k * y i k = 1) (hz : ∀ s, ∑ k, signed y s k ^ 2 ≤ c ^ 2) : η ≤ c := by
  have h1 : ∑ s, (M.G s * pauli (signed y s)).trace = ((2 * η : ℝ) : ℂ) := by
    calc ∑ s, (M.G s * pauli (signed y s)).trace
        = ∑ i, ((∑ s, ((sgn (s i) : ℝ) : ℂ) • M.G s) * pauli (y i)).trace := by
          simp only [pauli_signed, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul]
          exact Finset.sum_comm
      _ = ∑ i, (η : ℂ) * ((2 * ∑ k, v i k * y i k : ℝ) : ℂ) := by
          simp only [M.operator, Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul, smul_eq_mul]
      _ = ((2 * η : ℝ) : ℂ) := by
          rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, hy]
          push_cast; ring
  have h2 : ∑ s, (M.G s).trace = 2 := by rw [← Matrix.trace_sum, M.total]; simp
  have h3 : 0 ≤ ∑ s, (M.G s * effect c fun k => -signed y s k).trace.re := by
    refine Finset.sum_nonneg fun s _ => trace_mul_nonneg₂ (M.pos s) (effect_pos hc _ ?_)
    simpa using hz s
  have h4 : ∀ s, (M.G s * effect c fun k => -signed y s k).trace
      = c * (M.G s).trace - (M.G s * pauli (signed y s)).trace := fun s => by
    have : effect c (fun k => -signed y s k) = (c : ℂ) • 1 - pauli (signed y s) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [effect, pauli] <;> ring
    rw [this, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [← Complex.re_sum] at h3
  simp only [h4] at h3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2] at h3
  have : 0 ≤ c * 2 - 2 * η := by
    have e : ((c : ℂ) * 2 - ((2 * η : ℝ) : ℂ)).re = c * 2 - 2 * η := by simp
    rwa [e] at h3
  linarith

/-! ### Lemma 1 -/

/-- The set `K` of the proof of Lemma 1. -/
def K (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (ι → Fin 3 → ℝ) :=
  {x | ∃ (g : (ι → Bool) → ℝ) (m : (ι → Bool) → Fin 3 → ℝ), (∀ s, 0 ≤ g s) ∧ ∑ s, g s = 1 ∧
    (∀ s, ∑ k, m s k ^ 2 ≤ g s ^ 2) ∧ ∀ i k, x i k = ∑ s, sgn (s i) * m s k}

lemma convex_K : Convex ℝ (K ι) := by
  rintro x ⟨g, m, hg, hg1, hm, hx⟩ x' ⟨g', m', hg', hg1', hm', hx'⟩ a b ha hb hab
  refine ⟨fun s => a * g s + b * g' s, fun s k => a * m s k + b * m' s k, fun s => ?_, ?_, fun s => ?_, fun i k => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hg s)) (mul_nonneg hb (hg' s))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg1, hg1']; linarith
  · refine sq_add_le (mul_nonneg ha (hg s)) (mul_nonneg hb (hg' s)) ?_ ?_ <;>
      simp only [mul_pow, ← Finset.mul_sum] <;> gcongr
    · exact hm s
    · exact hm' s
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hx', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma card_pos' : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos

lemma zero_mem_interior_K : (0 : ι → Fin 3 → ℝ) ∈ interior (K ι) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hN := card_pos' (ι := ι)
  set N : ℝ := (Fintype.card (ι → Bool) : ℝ) with hNdef
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / (2 * (n + 1)), by positivity, fun x hx => ?_⟩
  have hx' : ∀ i k, |x i k| ≤ 1 / (2 * (n + 1)) := fun i k => by
    have h1 : ‖x‖ < 1 / (2 * (n + 1)) := by simpa using hx
    exact ((norm_le_pi_norm (x i) k).trans (norm_le_pi_norm x i)).trans h1.le
  refine ⟨fun _ => 1 / N, fun s k => signed x s k / N, fun _ => by positivity, ?_, fun s => ?_, fun i k => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_one_div_cancel hN.ne'
  · have h : ∀ k, signed x s k ^ 2 ≤ 1 / 4 := fun k => by
      have h1 : |signed x s k| ≤ 1 / 2 := by
        calc |signed x s k| ≤ ∑ i, |sgn (s i) * x i k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : ι, 1 / (2 * (n + 1)) := Finset.sum_le_sum fun i _ => by
              have : |sgn (s i)| = 1 := by cases s i <;> simp [sgn]
              rw [abs_mul, this, one_mul]; exact hx' i k
          _ = n * (1 / (2 * (n + 1))) := by simp [hn]
          _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have := sq_le_sq' (by linarith [abs_le.mp h1 |>.1]) (abs_le.mp h1 |>.2)
      linarith
    simp only [div_pow, ← Finset.sum_div]
    gcongr
    rw [Fin.sum_univ_three]; linarith [h 0, h 1, h 2]
  · simp only [mul_div_assoc', ← Finset.sum_div, sum_sgn_signed]
    rw [← hNdef]; field_simp

/-- A point `η v` of `K` is a joint measurement on one copy. -/
lemma oneCopy_of_mem {v : ι → Fin 3 → ℝ} {η : ℝ} (h : (fun i k => η * v i k) ∈ K ι) : Nonempty (OneCopy v η) := by
  obtain ⟨g, m, hg, hg1, hm, hx⟩ := h
  have hopp : ∀ F : (ι → Bool) → ℝ, ∑ s, F (opp s) = ∑ s, F s := fun F => Equiv.sum_comp opp F
  have hs : ∀ (s : ι → Bool) i, sgn (opp s i) = -sgn (s i) := fun s i => sgn_not _
  have hinv : ∀ s : ι → Bool, opp (opp s) = s := fun s => opp.left_inv s
  let p : (ι → Bool) → ℝ := fun s => g s / 2 + g (opp s) / 2
  let q : (ι → Bool) → Fin 3 → ℝ := fun s k => m s k / 2 + -m (opp s) k / 2
  have hp : ∑ s, p s = 1 := by
    simp only [p, Finset.sum_add_distrib, ← Finset.sum_div]; rw [hopp g, hg1]; norm_num
  have hq : ∀ k, ∑ s, q s k = 0 := fun k => by
    simp only [q, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hopp fun s => m s k]; ring
  have hps : ∀ i, ∑ s, sgn (s i) * p s = 0 := fun i => by
    have h1 := hopp fun s => sgn (s i) * p s
    have h2 : ∀ s, sgn (opp s i) * p (opp s) = -(sgn (s i) * p s) := fun s => by
      simp only [hs, p, hinv]; ring
    simp only [h2, Finset.sum_neg_distrib] at h1; linarith
  have hqs : ∀ i k, ∑ s, sgn (s i) * q s k = η * v i k := fun i k => by
    have h1 := hopp fun s => sgn (s i) * m s k
    simp only [hs] at h1
    have h2 := hx i k
    have h3 : ∑ s, sgn (s i) * q s k = (∑ s, sgn (s i) * m s k) / 2 + (∑ s, -sgn (s i) * m (opp s) k) / 2 := by
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by simp only [q]; ring
    rw [h3, h1, ← h2]; ring
  have hop : ∀ i, ∑ s, ((sgn (s i) : ℝ) : ℂ) • effect (p s) (q s) = (η : ℂ) • pauli (v i) := fun i => by
    have e0 : (∑ s, ((sgn (s i) : ℝ) : ℂ) * (p s : ℂ)) = 0 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (hps i)
    have e : ∀ k, (∑ s, ((sgn (s i) : ℝ) : ℂ) * (q s k : ℂ)) = η * v i k := fun k => by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (hqs i k)
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [effect, pauli, Matrix.sum_apply, mul_add, mul_sub, Finset.sum_add_distrib, e0, e,
        mul_left_comm _ I, ← Finset.mul_sum]
  refine ⟨⟨fun s => effect (p s) (q s), fun s => ?_, ?_, fun i ρ _ _ => ?_⟩⟩
  · refine effect_pos (by have := hg s; have := hg (opp s); positivity) _
      (sq_add_le (by have := hg s; positivity) (by have := hg (opp s); positivity) ?_ ?_) <;>
      simp only [div_pow, neg_sq, ← Finset.sum_div] <;> gcongr
    · exact hm s
    · exact hm _
  · have e0 : (∑ s, (p s : ℂ)) = 1 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hp
    have e : ∀ k, (∑ s, (q s k : ℂ)) = 0 := fun k => by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (hq k)
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [effect, pauli, Matrix.sum_apply, Finset.sum_add_distrib, e0, e, ← Finset.mul_sum]
  · have := congrArg (fun A => (A * ρ).trace) (hop i)
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at this
    rw [this, Matrix.trace_mul_comm]

/-- The conditions on the vectors `y` in Lemma 1, with the bound `c`. -/
def Dual (v y : ι → Fin 3 → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∑ i, ∑ k, v i k * y i k = 1 ∧ ∀ s, ∑ k, signed y s k ^ 2 ≤ c ^ 2

lemma oneCopy_zero (v : ι → Fin 3 → ℝ) : Nonempty (OneCopy v 0) :=
  oneCopy_of_mem (by simp only [zero_mul]; exact interior_subset zero_mem_interior_K)

lemma bddAbove_one [Nonempty ι] {v : ι → Fin 3 → ℝ} (hv : ∀ i, ∑ k, v i k ^ 2 = 1) :
    BddAbove {η | Nonempty (OneCopy v η)} := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨1, fun η ⟨M⟩ => M.le (y := Pi.single i (v i)) zero_le_one ?_ fun s => ?_⟩
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simpa [← sq] using hv i
  · have : ∀ k, signed (Pi.single i (v i)) s k = sgn (s i) * v i k := fun k => by
      rw [signed, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
    simp only [this, mul_pow, ← Finset.mul_sum, hv i]
    rw [sq, sgn_sq]; norm_num

/-- **Lemma 1.** `η₁` is the least `c` for which there are vectors `y` with `∑ v·y = 1` and `|∑ ± y| ≤ c`. -/
theorem lemma_one [Nonempty ι] {v : ι → Fin 3 → ℝ} (hv : ∀ i, ∑ k, v i k ^ 2 = 1) :
    IsLeast {c | ∃ y, Dual v y c} (eta₁ v) := by
  refine ⟨?_, fun c ⟨y, hc, hy, hz⟩ => csSup_le ⟨0, oneCopy_zero v⟩ fun η ⟨M⟩ => M.le hc hy hz⟩
  have hnot : (fun i k => eta₁ v * v i k) ∉ interior (K ι) := fun hin => by
    have hcont : Continuous fun t : ℝ => (fun i k => t * v i k : ι → Fin 3 → ℝ) := by fun_prop
    have hnear := hcont.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hin)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    have : eta₁ v + ε / 2 ∈ Metric.ball (eta₁ v) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
    have := le_csSup (bddAbove_one hv) (oneCopy_of_mem (hball this))
    change eta₁ v + ε / 2 ≤ eta₁ v at this
    linarith
  obtain ⟨f, u, hf0, hfK, hfv⟩ := geometric_hahn_banach_of_nonempty_interior convex_K
    (convex_singleton (fun i k => eta₁ v * v i k)) (Set.disjoint_singleton_right.mpr hnot)
    ⟨0, zero_mem_interior_K⟩ (Set.singleton_nonempty _)
  have hfv := hfv _ rfl
  let y : ι → Fin 3 → ℝ := fun i k => f (Pi.single i (Pi.single k 1))
  have hf : ∀ x : ι → Fin 3 → ℝ, f x = ∑ i, ∑ k, x i k * y i k := fun x => by
    have : x = ∑ i, ∑ k, x i k • (Pi.single i (Pi.single k 1) : ι → Fin 3 → ℝ) := by
      ext i k
      simp [Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply]
    conv_lhs => rw [this]
    simp [map_sum, y]
  have hu : 0 ≤ u := by simpa using hfK 0 (interior_subset zero_mem_interior_K)
  have hz : ∀ s, ∑ k, signed y s k ^ 2 ≤ u ^ 2 := fun s => by
    set w := ∑ k, signed y s k ^ 2 with hw
    have hw0 : 0 ≤ w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hw0.eq_or_lt with h | h
    · rw [← h]; positivity
    have hr : 0 < √w := Real.sqrt_pos.mpr h
    have hr2 : √w ^ 2 = w := Real.sq_sqrt hw0
    have hmem : (fun i k => sgn (s i) * (signed y s k / √w)) ∈ K ι := by
      refine ⟨Pi.single s 1, Pi.single s fun k => signed y s k / √w, fun t => ?_, by simp, fun t => ?_, fun i k => ?_⟩
      · by_cases ht : t = s
        · subst ht; simp
        · simp [Pi.single_eq_of_ne ht]
      · by_cases ht : t = s
        · subst ht; simp only [Pi.single_eq_same, div_pow, ← Finset.sum_div, ← hw, hr2]
          rw [div_self h.ne']; norm_num
        · simp [Pi.single_eq_of_ne ht]
      · rw [Finset.sum_eq_single s (fun t _ ht => by simp [Pi.single_eq_of_ne ht]) (by simp)]; simp
    have h1 := hfK _ hmem
    have h2 : f (fun i k => sgn (s i) * (signed y s k / √w)) = √w := by
      rw [hf, Finset.sum_comm]
      have : ∀ k, ∑ i, sgn (s i) * (signed y s k / √w) * y i k = signed y s k ^ 2 / √w := fun k => by
        calc ∑ i, sgn (s i) * (signed y s k / √w) * y i k
            = ∑ i, signed y s k / √w * (sgn (s i) * y i k) := Finset.sum_congr rfl fun _ _ => by ring
          _ = signed y s k / √w * signed y s k := by rw [← Finset.mul_sum]; rfl
          _ = signed y s k ^ 2 / √w := by ring
      simp only [this, ← Finset.sum_div, ← hw]
      rw [div_eq_iff hr.ne', ← sq, hr2]
    rw [h2] at h1
    rw [← hr2]; gcongr
  have hupos : 0 < u := by
    refine hu.lt_of_ne fun h0 => hf0 ?_
    have hzero : ∀ s k, signed y s k = 0 := fun s k => by
      have h1 := Finset.single_le_sum (f := fun k => signed y s k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 := hz s
      rw [← h0] at h2
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simpa using h1.trans h2) (sq_nonneg _))
    have hy0 : ∀ i k, y i k = 0 := fun i k => by
      have h1 := sum_sgn_signed y i k
      simp only [hzero, mul_zero, Finset.sum_const_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left card_pos'.ne'
    ext x; simp [hf, hy0]
  set d := ∑ i, ∑ k, v i k * y i k with hd
  have hfd : f (fun i k => eta₁ v * v i k) = eta₁ v * d := by
    rw [hf, hd]; simp only [Finset.mul_sum, mul_assoc]
  rw [hfd] at hfv
  have h1 : 0 ≤ eta₁ v := le_csSup (bddAbove_one hv) (oneCopy_zero v)
  have hdpos : 0 < d := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos h1 (not_lt.mp hneg)
    linarith
  refine ⟨fun i k => y i k / d, h1, ?_, fun s => ?_⟩
  · simp only [mul_div_assoc', ← Finset.sum_div, ← hd]; exact div_self hdpos.ne'
  · have : ∀ k, signed (fun i k => y i k / d) s k = signed y s k / d := fun k => by
      simp only [signed, mul_div_assoc', ← Finset.sum_div]
    simp only [this, div_pow, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact (hz s).trans (by gcongr)

end Copies

/-! ### Lemma 2, for two copies -/

open scoped Kronecker

/-- `√2` times the isometry from spin 1 onto the symmetric states of two qubits. -/
def iso : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ := fun p =>
  (!![![1, -I, 0], ![0, 0, -1]; ![0, 0, -1], ![-1, -I, 0]] : Matrix (Fin 2) (Fin 2) (Fin 3 → ℂ)) p.1 p.2

/-- `√2` times the singlet state. -/
def singlet : Fin 2 × Fin 2 → ℂ := fun p => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2

/-- The part of an operator on two qubits that acts on spin 1. -/
noncomputable def compress (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • (isoᴴ * A * iso)

/-- An operator on spin 1, put back on two qubits. -/
noncomputable def expand (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (iso * A * isoᴴ)

lemma half_nonneg : (0 : ℂ) ≤ 1 / 2 := by
  have : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0:ℝ) ≤ 1 / 2)
  simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_ofNat] using this

lemma compress_pos {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hA : A.PosSemidef) : (compress A).PosSemidef :=
  (hA.conjTranspose_mul_mul_same iso).smul half_nonneg

lemma expand_pos {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) : (expand A).PosSemidef :=
  (hA.mul_mul_conjTranspose_same iso).smul half_nonneg

lemma compress_one : compress 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [compress, iso, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf

lemma expand_one : expand 1 + (1 / 2 : ℂ) • vecMulVec singlet (star singlet) = 1 := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [expand, iso, singlet, vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf

/-- Expectations in the states `ρ ⊗ ρ` fix the part of an operator that acts on spin 1. -/
lemma compress_eq {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {η : ℝ} {v : Fin 3 → ℝ}
    (h : ∀ r : Fin 3 → ℝ, ∑ k, r k ^ 2 ≤ 1 → (A * (state r ⊗ₖ state r)).trace = η * (state r * pauli v).trace) :
    compress A = (η : ℂ) • spin v := by
  have h0 := h ![0, 0, 0] (by simp [Fin.sum_univ_three])
  have h1 := h ![1, 0, 0] (by simp [Fin.sum_univ_three])
  have h1' := h ![-1, 0, 0] (by simp [Fin.sum_univ_three])
  have h2 := h ![0, 1, 0] (by simp [Fin.sum_univ_three])
  have h2' := h ![0, -1, 0] (by simp [Fin.sum_univ_three])
  have h3 := h ![0, 0, 1] (by simp [Fin.sum_univ_three])
  have h3' := h ![0, 0, -1] (by simp [Fin.sum_univ_three])
  have h12 := h ![1 / 2, 1 / 2, 0] (by simp [Fin.sum_univ_three]; norm_num)
  have h13 := h ![1 / 2, 0, 1 / 2] (by simp [Fin.sum_univ_three]; norm_num)
  have h23 := h ![0, 1 / 2, 1 / 2] (by simp [Fin.sum_univ_three]; norm_num)
  simp [state, effect, pauli, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    at h0 h1 h1' h2 h2' h3 h3' h12 h13 h23
  have i2 : I ^ 2 = -1 := I_sq
  ring_nf at h0 h1 h1' h2 h2' h3 h3' h12 h13 h23
  simp only [i2] at h0 h1 h1' h2 h2' h3 h3' h12 h13 h23
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [compress, iso, spin, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf <;> (try simp only [i2])
  · linear_combination h2 + h2' + h3 + h3' - h1 - h1'
  · linear_combination (norm := (ring_nf; try simp only [i2]; try ring_nf)) 2 * h0 + 3/2 * h1 - 1/2 * h1' + 3/2 * h2 - 1/2 * h2' - I/2 * h3 + I/2 * h3' - 4 * h12
  · linear_combination (norm := (ring_nf; try simp only [i2]; try ring_nf)) 2 * h0 + 3/2 * h1 - 1/2 * h1' + I/2 * h2 - I/2 * h2' + 3/2 * h3 - 1/2 * h3' - 4 * h13
  · linear_combination (norm := (ring_nf; try simp only [i2]; try ring_nf)) 2 * h0 + 3/2 * h1 - 1/2 * h1' + 3/2 * h2 - 1/2 * h2' + I/2 * h3 - I/2 * h3' - 4 * h12
  · linear_combination h1 + h1' + h3 + h3' - h2 - h2'
  · linear_combination (norm := (ring_nf; try simp only [i2]; try ring_nf)) 2 * h0 - I/2 * h1 + I/2 * h1' + 3/2 * h2 - 1/2 * h2' + 3/2 * h3 - 1/2 * h3' - 4 * h23
  · linear_combination (norm := (ring_nf; try simp only [i2]; try ring_nf)) 2 * h0 + 3/2 * h1 - 1/2 * h1' - I/2 * h2 + I/2 * h2' + 3/2 * h3 - 1/2 * h3' - 4 * h13
  · linear_combination (norm := (ring_nf; try simp only [i2]; try ring_nf)) 2 * h0 + I/2 * h1 - I/2 * h1' + 3/2 * h2 - 1/2 * h2' + 3/2 * h3 - 1/2 * h3' - 4 * h23
  · linear_combination h1 + h1' + h2 + h2' - h3 - h3'

/-- The expectation of `v·J`, put back on two qubits, in the state `ρ ⊗ ρ`. -/
lemma trace_expand_spin (v : Fin 3 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (expand (spin v) * (ρ ⊗ₖ ρ)).trace = ρ.trace * (ρ * pauli v).trace := by
  simp [expand, iso, spin, pauli, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  ring_nf
  simp only [I_sq]
  ring

/-- The weight of the singlet in each outcome, the same for all. -/
noncomputable def rest (ι : Type*) [Fintype ι] [DecidableEq ι] : ℂ := ((Fintype.card (ι → Bool) : ℝ)⁻¹ : ℝ)

section Final
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 2, for two copies.** Sharpness `η` is attainable on two copies if and only if there are positive operators on
spin 1 that sum to `1` and have the signed sums `η v·J`. -/
theorem lemma_two (v : ι → Fin 3 → ℝ) (η : ℝ) : Nonempty (TwoCopies v η) ↔ Nonempty (Joint v η) := by
  constructor
  · rintro ⟨M⟩
    have hlin : ∀ (c : (ι → Bool) → ℂ), compress (∑ s, c s • M.G s) = ∑ s, c s • compress (M.G s) := fun c => by
      simp only [compress, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    refine ⟨⟨fun s => compress (M.G s), fun s => compress_pos (M.pos s), ?_, fun i => ?_⟩⟩
    · have := hlin fun _ => 1
      simp only [one_smul, M.total, compress_one] at this
      exact this.symm
    · rw [← hlin]
      refine compress_eq fun r hr => ?_
      rw [Matrix.sum_mul, Matrix.trace_sum]
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      exact M.marginal i _ (state_pos hr) (state_trace r)
  · rintro ⟨M⟩
    have hN := card_pos' (ι := ι)
    have hlin : ∀ (c : (ι → Bool) → ℂ), ∑ s, c s • expand (M.G s) = expand (∑ s, c s • M.G s) := fun c => by
      simp only [expand, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have hP : ((1 / 2 : ℂ) • vecMulVec singlet (star singlet)).PosSemidef :=
      (posSemidef_vecMulVec_self_star singlet).smul half_nonneg
    have hrest : (0 : ℂ) ≤ rest ι := by
      unfold rest; exact_mod_cast (inv_pos.mpr hN).le
    refine ⟨⟨fun s => expand (M.G s) + rest ι • ((1 / 2 : ℂ) • vecMulVec singlet (star singlet)),
      fun s => (expand_pos (M.pos s)).add (hP.smul hrest), ?_, fun i ρ _ hρ => ?_⟩⟩
    · have h1 := hlin fun _ => 1
      simp only [one_smul, M.total] at h1
      have h2 : (Fintype.card (ι → Bool) : ℂ) * rest ι = 1 := by
        unfold rest; push_cast
        exact mul_inv_cancel₀ (by exact_mod_cast hN.ne')
      rw [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h2,
        one_smul, expand_one]
    · have h1 : ∑ s : ι → Bool, ((sgn (s i) : ℝ) : ℂ) = 0 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (sum_sgn i)
      have h2 : ∀ s : ι → Bool, ((sgn (s i) : ℝ) : ℂ) * ((expand (M.G s) + rest ι • ((1 / 2 : ℂ) • vecMulVec singlet (star singlet))) * (ρ ⊗ₖ ρ)).trace
          = ((((sgn (s i) : ℝ) : ℂ) • expand (M.G s)) * (ρ ⊗ₖ ρ)).trace
            + ((sgn (s i) : ℝ) : ℂ) * ((rest ι • ((1 / 2 : ℂ) • vecMulVec singlet (star singlet))) * (ρ ⊗ₖ ρ)).trace := fun s => by
        simp only [Matrix.add_mul, Matrix.trace_add, mul_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul, h1, zero_mul, add_zero]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hlin, M.marginal i]
      have h3 : expand ((η : ℂ) • spin (v i)) = (η : ℂ) • expand (spin (v i)) := by
        simp only [expand, Matrix.mul_smul, Matrix.smul_mul]; exact smul_comm _ _ _
      rw [h3, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_expand_spin, hρ, one_mul]

/-- The second copy may be ignored. -/
lemma two_of_one {v : ι → Fin 3 → ℝ} {η : ℝ} (M : OneCopy v η) : Nonempty (TwoCopies v η) := by
  refine ⟨⟨fun s => M.G s ⊗ₖ 1, fun s => (M.pos s).kronecker Matrix.PosSemidef.one, ?_, fun i ρ hρ h1 => ?_⟩⟩
  · rw [← Matrix.one_kronecker_one, ← M.total]
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp [Matrix.sum_apply, Finset.sum_mul]
  · simp only [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.one_mul, h1, mul_one]
    exact M.marginal i ρ hρ h1

lemma pos_of_dual {v y : ι → Fin 3 → ℝ} {c : ℝ} (h : Dual v y c) : 0 < c := by
  obtain ⟨hc, hy, hz⟩ := h
  refine hc.lt_of_ne fun h0 => ?_
  have hzero : ∀ s k, signed y s k = 0 := fun s k => by
    have h1 := Finset.single_le_sum (f := fun k => signed y s k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h2 := hz s
    rw [← h0] at h2
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simpa using h1.trans h2) (sq_nonneg _))
  have hy0 : ∀ i k, y i k = 0 := fun i k => by
    have h1 := sum_sgn_signed y i k
    simp only [hzero, mul_zero, Finset.sum_const_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left card_pos'.ne'
  simp [hy0] at hy

lemma eta₂_le {v : ι → Fin 3 → ℝ} {C : ℝ} (h : ∀ η, Joint v η → η ≤ C) : eta₁ v ≤ eta₂ v ∧ eta₂ v ≤ C := by
  have hb : ∀ η ∈ {η | Nonempty (TwoCopies v η)}, η ≤ C := fun η hη => by
    obtain ⟨M⟩ := (lemma_two v η).mp hη
    exact h η M
  obtain ⟨M0⟩ := oneCopy_zero v
  exact ⟨csSup_le_csSup ⟨C, hb⟩ ⟨0, ⟨M0⟩⟩ fun η ⟨M⟩ => two_of_one M, csSup_le ⟨0, two_of_one M0⟩ hb⟩

/-- **Theorem 3, for two copies.** A second copy raises the sharpness by a factor of at most `3/2`. -/
theorem second_copy [Nonempty ι] {v : ι → Fin 3 → ℝ} (hv : ∀ i, ∑ k, v i k ^ 2 = 1) :
    eta₁ v ≤ eta₂ v ∧ eta₂ v ≤ 3 / 2 * eta₁ v := by
  obtain ⟨y, h⟩ := (lemma_one hv).1
  exact eta₂_le fun η M => gain_le (pos_of_dual h) M h.2.1 h.2.2

/-- **Theorem 3, for two copies and directions in a plane.** The factor is at most `√2`. -/
theorem second_copy_of_plane [Nonempty ι] {v : ι → Fin 3 → ℝ} (hv : ∀ i, ∑ k, v i k ^ 2 = 1) (hplane : ∀ i, v i 2 = 0) :
    eta₂ v ≤ √2 * eta₁ v := by
  obtain ⟨y, h⟩ := (lemma_one hv).1
  let y' : ι → Fin 3 → ℝ := fun i => ![y i 0, y i 1, 0]
  have h' : Dual v y' (eta₁ v) := by
    refine ⟨h.1, ?_, fun s => le_trans ?_ (h.2.2 s)⟩
    · rw [← h.2.1]
      exact Finset.sum_congr rfl fun i _ => by simp [y', Fin.sum_univ_three, hplane i]
    · simp only [Fin.sum_univ_three, signed, y']
      simp
      positivity
  exact (eta₂_le fun η M => gain_le_of_plane (pos_of_dual h') M h'.2.1 (fun i => by simp [y']) h'.2.2).2

end Final
end SecondCopy
