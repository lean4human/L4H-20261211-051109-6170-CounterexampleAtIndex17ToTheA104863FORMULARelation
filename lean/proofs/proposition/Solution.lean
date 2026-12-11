import Mathlib
import Target

/-!
The floor-norm recurrence with seed (10, 30) is z(n+2) = Nat.sqrt (z(n)^2 + z(n+1)^2), so the
sequence exists and is unique. Its zero-indexed terms 12, 14 and 16 are 358, 578 and 935, and
935 differs from 578 + 358 + 1 = 937, so the printed relation fails at the first index it covers.
-/

def a104863_z : ℕ → ℕ
  | 0 => 10
  | 1 => 30
  | (n + 2) => Nat.sqrt (a104863_z n ^ 2 + a104863_z (n + 1) ^ 2)

theorem a104863_step (n : ℕ) :
    a104863_z (n + 2) = Nat.sqrt (a104863_z n ^ 2 + a104863_z (n + 1) ^ 2) := by
  rw [a104863_z]

theorem a104863_floor (a b : ℕ) :
    ⌊Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)⌋ = ((Nat.sqrt (a ^ 2 + b ^ 2) : ℕ) : ℤ) := by
  have h : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = ((a ^ 2 + b ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.floor_real_sqrt_eq_nat_sqrt]

theorem a104863_exists : IsFloorNorm2 10 30 a104863_z := by
  refine ⟨rfl, rfl, fun n => ?_⟩
  rw [a104863_floor, a104863_step]

theorem a104863_uniq (z : ℕ → ℕ) (hz : IsFloorNorm2 10 30 z) :
    ∀ n, z n = a104863_z n ∧ z (n + 1) = a104863_z (n + 1) := by
  obtain ⟨h0, h1, hrec⟩ := hz
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hk := hrec k
    rw [a104863_floor] at hk
    show z (k + 2) = a104863_z (k + 2)
    rw [a104863_step, ← ih.1, ← ih.2]
    exact_mod_cast hk

theorem a104863_vals : a104863_z 12 = 358 ∧ a104863_z 14 = 578 ∧ a104863_z 16 = 935 := by
  have h0 : a104863_z 0 = 10 := rfl
  have h1 : a104863_z 1 = 30 := rfl
  have h2 : a104863_z 2 = 31 := by rw [a104863_step, h0, h1]; norm_num
  have h3 : a104863_z 3 = 43 := by rw [a104863_step, h1, h2]; norm_num
  have h4 : a104863_z 4 = 53 := by rw [a104863_step, h2, h3]; norm_num
  have h5 : a104863_z 5 = 68 := by rw [a104863_step, h3, h4]; norm_num
  have h6 : a104863_z 6 = 86 := by rw [a104863_step, h4, h5]; norm_num
  have h7 : a104863_z 7 = 109 := by rw [a104863_step, h5, h6]; norm_num
  have h8 : a104863_z 8 = 138 := by rw [a104863_step, h6, h7]; norm_num
  have h9 : a104863_z 9 = 175 := by rw [a104863_step, h7, h8]; norm_num
  have h10 : a104863_z 10 = 222 := by rw [a104863_step, h8, h9]; norm_num
  have h11 : a104863_z 11 = 282 := by rw [a104863_step, h9, h10]; norm_num
  have h12 : a104863_z 12 = 358 := by rw [a104863_step, h10, h11]; norm_num
  have h13 : a104863_z 13 = 455 := by rw [a104863_step, h11, h12]; norm_num
  have h14 : a104863_z 14 = 578 := by rw [a104863_step, h12, h13]; norm_num
  have h15 : a104863_z 15 = 735 := by rw [a104863_step, h13, h14]; norm_num
  have h16 : a104863_z 16 = 935 := by rw [a104863_step, h14, h15]; norm_num
  exact ⟨h12, h14, h16⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨a104863_z, a104863_exists⟩, ?_⟩
  intro z hz h
  have e := h 0
  simp only [zero_add] at e
  rw [(a104863_uniq z hz 16).1, (a104863_uniq z hz 14).1, (a104863_uniq z hz 12).1] at e
  obtain ⟨v12, v14, v16⟩ := a104863_vals
  rw [v12, v14, v16] at e
  norm_num at e
