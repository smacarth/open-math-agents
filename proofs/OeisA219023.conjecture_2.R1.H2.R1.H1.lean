import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1
import Mathlib

-- Step OeisA219023.conjecture_2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA219023.conjecture_2.R1.H2.R1
-- Credit: @smacarth. Finite check for 3569 <= n <= 4500 (the hypotheses force 3568 < n <= 4500).
-- One witness p per n; the kernel checks each with a verified trial-division primality test
-- (decide +kernel), so no entry is trusted. Method follows the accepted proof of the sibling step
-- OeisA219023.conjecture_2.R1.H1. Largest number tested: below 4500^2 + 4500.

namespace OMA.AOeisA219023_c2_R1H2R1H1Tab

/-- `noDiv p f d = true`: with `d % 6 = 5`, no `m ≥ d` with `m % 6 ∈ (1, 5)` and `m * m ≤ p` divides `p`. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true
      else if Nat.beq (p % d) 0 then false
      else if Nat.beq (p % (d + 2)) 0 then false
      else noDiv p f (d + 6)

/-- Primality test: not divisible by 2 or 3, then trial division by `6k ± 1` with budget 800. -/
def isPrimeB (p : ℕ) : Bool :=
  Nat.ble 5 p && (decide (p % 2 ≠ 0) && (decide (p % 3 ≠ 0) && noDiv p 800 5))

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p →
    (m % 6 = 1 ∨ m % 6 = 5) → d % 6 = 5 → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hm6 hd6 hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        by_cases h3 : Nat.beq (p % (d + 2)) 0 = true
        · rw [if_pos h3] at h; exact Bool.false_ne_true h
        · rw [if_neg h3] at h
          rw [Nat.beq_eq] at h2 h3
          by_cases e1 : m = d
          · subst e1; exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
          by_cases e2 : m = d + 2
          · subst e2; exact h3 (Nat.mod_eq_zero_of_dvd hdiv)
          exact ih (d + 6) h m (by omega) hmm hm6 (by omega) hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨h5, h2, h3, h⟩ := h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hd := Nat.minFac_dvd p
  have hq2 : p.minFac ≠ 2 := fun e => h2 (Nat.mod_eq_zero_of_dvd (e ▸ hd))
  have hq3 : p.minFac ≠ 3 := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hd))
  have hm6 : p.minFac % 6 = 1 ∨ p.minFac % 6 = 5 := by
    have h2' : ¬ 2 ∣ p.minFac := fun d2 =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp d2).symm
    have h3' : ¬ 3 ∣ p.minFac := fun d3 =>
      hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp d3).symm
    omega
  have hge : 5 ≤ p.minFac := by have := hmp.two_le; omega
  exact noDiv_sound p 800 5 h p.minFac hge (by rw [← pow_two]; exact hsq) hm6 rfl hd

/-- The condition certified for `n` with witness `p`. -/
def good (n p : ℕ) : Bool :=
  isPrimeB p && (decide (n < p) && (decide (p < 2 * n) && (isPrimeB (n ^ 2 - n + p) && isPrimeB (n ^ 2 + n - p))))

/-- `checkList n l`: entry `i` of `l` is a witness for `n + i`. -/
def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List ℕ) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

theorem good_sound (n p : ℕ) (h : good n p = true) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧
      Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  exact ⟨p, isPrimeB_sound _ a0, a1, a2, isPrimeB_sound _ a3, isPrimeB_sound _ a4⟩

theorem chunk {l : List ℕ} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

def w0 : List ℕ := [3851, 3767, 3583, 3917, 3793, 3889, 4253, 3719, 3739, 3911, 4099, 3637, 4001, 3769, 4231, 4019, 3631, 4651, 4679, 3643, 4219, 3767, 3823, 3739, 4001]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 3569 w0 = true := by decide +kernel

def w1 : List ℕ := [3709, 4243, 3833, 3767, 3733, 3767, 3797, 3709, 4637, 3673, 3919, 3671, 3671, 4987, 3803, 4289, 4297, 4001, 3767, 6163, 3797, 4111, 4513, 5507, 4003]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 3594 w1 = true := by decide +kernel

def w2 : List ℕ := [3847, 4049, 3623, 6079, 4943, 3967, 3697, 3761, 3989, 5503, 5147, 3659, 3793, 4547, 3671, 4561, 4421, 3889, 4987, 4133, 3761, 3697, 3821, 4057, 3943]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 3619 w2 = true := by decide +kernel

def w3 : List ℕ := [4019, 3853, 3691, 4679, 3911, 3931, 3677, 3739, 4099, 3671, 3919, 4987, 4721, 3877, 4093, 3821, 3677, 4021, 3767, 3671, 3919, 4133, 3989, 3847, 5021]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 3644 w3 = true := by decide +kernel

def w4 : List ℕ := [3739, 4327, 4493, 3917, 4273, 3719, 3793, 4273, 7247, 4253, 4099, 4703, 3733, 6229, 4211, 4001, 3709, 3833, 3919, 3793, 3929, 3821, 4441, 5399, 4243]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 3669 w4 = true := by decide +kernel

def w5 : List ℕ := [3847, 3767, 4139, 3877, 4253, 3727, 3823, 4583, 3767, 3793, 4721, 3727, 4021, 3797, 3911, 4591, 3929, 3833, 4447, 3761, 4597, 4567, 3821, 3907, 4021]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 3694 w5 = true := by decide +kernel

def w6 : List ℕ := [3851, 3803, 4021, 3779, 4871, 4159, 3947, 3851, 5737, 4373, 3769, 6301, 4049, 4259, 4021, 4931, 3847, 4261, 3917, 4111, 3769, 3761, 4339, 4597, 3821]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 3719 w6 = true := by decide +kernel

def w7 : List ℕ := [4127, 3793, 3821, 4099, 4651, 3851, 3847, 3769, 5099, 4001, 3889, 4073, 4099, 3847, 5021, 3907, 3967, 3833, 3989, 4021, 4457, 3823, 3823, 6089, 4231]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 3744 w7 = true := by decide +kernel

def w8 : List ℕ := [3889, 4079, 4079, 4549, 3911, 3821, 3931, 4139, 3847, 3853, 4241, 3847, 4129, 4637, 3853, 4099, 4079, 4363, 4567, 5573, 4909, 4297, 3923, 3877, 5503]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 3769 w8 = true := by decide +kernel

def w9 : List ℕ := [3821, 4001, 3853, 5009, 4793, 4231, 3833, 3911, 3847, 4133, 3919, 3853, 4211, 4049, 4051, 4007, 3917, 4519, 5099, 3833, 3907, 3911, 3853, 4027, 6143]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 3794 w9 = true := by decide +kernel

def w10 : List ℕ := [4001, 3919, 4229, 4339, 4021, 3881, 3931, 3889, 4217, 4021, 4057, 4157, 3881, 4129, 3911, 3917, 3853, 4481, 4019, 4021, 3947, 3881, 5023, 3947, 4021]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 3819 w10 = true := by decide +kernel

def w11 : List ℕ := [3931, 4547, 4013, 4177, 4703, 3929, 3853, 4079, 4049, 4783, 4229, 4057, 4099, 4019, 3923, 4621, 3863, 3911, 4129, 4271, 4099, 4129, 4649, 3917, 4201]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 3844 w11 = true := by decide +kernel

def w12 : List ℕ := [3989, 3931, 4003, 4289, 3923, 4297, 4001, 4051, 4339, 4523, 3881, 4099, 4049, 4007, 4813, 4229, 3943, 4129, 4007, 5231, 4441, 3911, 3931, 4159, 4073]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 3869 w12 = true := by decide +kernel

def w13 : List ℕ := [4019, 4099, 4001, 4217, 4831, 4007, 4003, 4519, 4349, 5101, 4261, 4217, 3919, 4639, 4673, 3929, 4261, 4679, 3919, 4513, 4211, 4021, 3919, 4049, 4091]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 3894 w13 = true := by decide +kernel

def w14 : List ℕ := [4099, 4637, 4129, 5659, 4463, 4007, 4423, 4019, 4007, 3931, 4691, 4127, 4093, 4409, 4243, 4261, 4073, 4013, 4099, 5531, 4231, 4099, 4679, 4177, 4483]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 3919 w14 = true := by decide +kernel

def w15 : List ℕ := [4349, 4079, 5443, 4679, 4111, 4597, 4133, 4001, 5227, 4241, 4297, 3967, 4799, 4159, 4363, 4457, 4049, 4273, 5147, 4003, 4441, 4007, 4049, 4057, 4253]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 3944 w15 = true := by decide +kernel

def w16 : List ℕ := [4129, 4759, 4691, 5179, 5323, 4799, 4423, 4231, 4649, 4001, 4111, 4271, 4049, 4327, 4133, 4049, 4111, 4931, 4099, 4261, 4649, 4013, 4231, 4049, 4111]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 3969 w16 = true := by decide +kernel

def w17 : List ℕ := [4021, 4157, 4001, 4219, 4973, 4259, 4129, 4019, 4007, 4021, 4079, 4073, 4159, 5939, 4253, 4861, 4127, 4219, 4567, 5231, 4021, 4723, 4973, 4049, 4111]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 3994 w17 = true := by decide +kernel

def w18 : List ℕ := [4241, 4201, 4111, 4397, 4721, 4231, 4283, 4219, 4327, 6911, 4127, 4219, 4349, 4099, 4813, 4139, 4451, 4231, 4637, 4591, 4801, 4721, 4099, 4129, 4583]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 4019 w18 = true := by decide +kernel

def w19 : List ℕ := [4157, 4831, 4079, 4157, 4831, 4217, 4159, 4759, 4337, 4273, 4507, 4139, 4073, 5407, 5051, 4139, 4099, 4271, 4799, 4231, 4217, 4091, 4111, 4397, 4253]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 4044 w19 = true := by decide +kernel

def w20 : List ℕ := [4159, 4133, 4099, 4339, 4091, 4159, 4129, 4091, 4157, 4651, 4241, 4729, 4153, 4217, 4663, 4507, 4457, 4253, 4507, 4133, 4211, 4357, 4799, 4919, 4273]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 4069 w20 = true := by decide +kernel

def w21 : List ℕ := [4259, 4289, 4549, 4217, 4283, 4597, 4451, 4349, 4159, 4703, 4139, 4297, 4373, 4357, 4801, 4259, 4201, 4603, 4139, 4271, 4231, 4139, 4133, 4507, 4271]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 4094 w21 = true := by decide +kernel

def w22 : List ℕ := [4231, 4177, 4793, 4447, 4513, 4451, 4139, 4129, 5519, 4793, 4447, 4373, 4259, 5827, 4211, 4201, 4483, 4253, 4177, 4201, 4259, 4349, 4201, 4919, 4241]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 4119 w22 = true := by decide +kernel

def w23 : List ℕ := [4567, 4283, 4259, 4657, 4691, 4421, 4153, 4229, 4889, 4231, 4421, 4253, 4591, 5897, 4261, 4357, 4259, 4549, 5527, 5351, 4567, 4243, 4409, 4447, 5023]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 4144 w23 = true := by decide +kernel

def w24 : List ℕ := [4217, 4373, 5281, 4337, 4231, 4231, 4217, 4261, 5107, 4703, 4219, 4243, 4211, 5009, 4561, 4457, 4357, 4273, 5099, 4733, 4651, 4397, 4219, 4327, 4283]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 4169 w24 = true := by decide +kernel

def w25 : List ℕ := [4201, 4273, 5861, 4289, 4933, 4451, 4271, 4549, 4547, 4231, 4357, 5297, 4253, 5527, 4421, 5189, 5023, 4793, 4339, 6553, 4451, 4229, 4243, 4679, 4723]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 4194 w25 = true := by decide +kernel

def w26 : List ℕ := [4231, 4451, 4493, 5059, 6311, 4547, 4513, 4283, 4337, 5821, 4679, 4603, 4603, 4337, 4283, 4657, 4253, 4423, 5167, 4241, 4457, 4261, 4481, 5059, 4273]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 4219 w26 = true := by decide +kernel

def w27 : List ℕ := [4337, 4259, 4729, 5009, 4903, 4549, 4253, 4519, 4549, 4271, 4519, 4561, 4289, 4519, 4903, 4337, 4271, 4801, 4649, 4583, 4441, 4463, 4409, 5059, 4721]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 4244 w27 = true := by decide +kernel

def w28 : List ℕ := [4481, 4639, 4373, 5009, 5413, 4637, 4637, 4519, 4877, 4493, 5449, 4409, 4639, 7237, 4733, 4337, 4957, 4733, 5119, 5503, 5039, 4391, 4933, 4547, 4421]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 4269 w28 = true := by decide +kernel

def w29 : List ℕ := [4339, 4649, 4549, 4447, 4463, 4409, 4813, 5009, 4889, 4591, 4481, 4451, 5443, 6029, 4421, 5107, 4337, 4831, 4357, 5303, 4831, 4519, 4733, 5009, 4663]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 4294 w29 = true := by decide +kernel

def w30 : List ℕ := [5009, 4357, 5653, 6869, 4441, 4987, 4451, 4349, 5167, 5153, 4421, 4603, 4493, 4447, 4801, 4451, 4561, 4759, 4649, 4463, 4657, 4397, 4421, 4657, 4871]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 4319 w30 = true := by decide +kernel

def w31 : List ℕ := [4831, 5113, 4481, 5387, 6793, 4679, 4423, 5419, 5099, 4423, 4447, 4451, 4603, 6247, 5591, 4567, 4423, 4703, 4397, 4993, 5351, 4441, 5689, 4637, 4723]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 4344 w31 = true := by decide +kernel

def w32 : List ℕ := [4987, 4523, 4451, 4987, 6173, 4441, 4447, 4751, 4567, 4483, 4967, 4421, 4759, 4967, 4801, 4951, 4409, 4561, 4597, 5813, 4409, 4507, 4643, 4517, 5281]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 4369 w32 = true := by decide +kernel

def w33 : List ℕ := [4877, 4861, 4729, 4649, 4481, 4441, 4547, 4423, 4789, 5573, 4547, 5107, 5501, 4817, 4801, 4931, 4703, 5419, 4547, 4451, 5869, 4889, 5009, 5527, 4931]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 4394 w33 = true := by decide +kernel

def w34 : List ℕ := [4441, 4549, 4973, 4597, 4813, 4451, 4549, 4621, 5039, 4603, 5059, 4463, 4639, 6469, 4523, 4451, 4513, 4751, 4649, 4993, 4889, 5279, 4909, 5099, 4451]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 4419 w34 = true := by decide +kernel

def w35 : List ℕ := [4507, 4817, 4723, 5827, 4721, 5839, 4813, 4679, 5237, 4861, 4889, 4759, 4519, 4889, 4931, 4549, 4943, 4603, 4969, 4691, 4597, 4549, 4481, 4679, 5281]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 4444 w35 = true := by decide +kernel

def w36 : List ℕ := [5471, 4481, 4603, 4679, 4481, 4969, 4517, 4931, 5449, 6011, 4649, 4651, 4733, 4789, 4603, 4649, 4513, 4651, 5087, 4703, 4729, 4643, 4733, 4507, 4703]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 4469 w36 = true := by decide +kernel

def w37 : List ℕ := [4657, 4801, 4889, 4657, 4813, 4919, 4663]
theorem len37 : w37.length = 7 := rfl
theorem ok37 : checkList 4494 w37 = true := by decide +kernel

/-- Every `n` with `3569 ≤ n ≤ 4500` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 3569 ≤ n) (h2 : n ≤ 4500) : ∃ x, good n x = true := by
  by_cases c0 : n < 3594
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 3619
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 3644
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 3669
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 3694
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 3719
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 3744
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 3769
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 3794
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 3819
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 3844
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 3869
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 3894
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 3919
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 3944
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 3969
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 3994
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 4019
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 4044
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 4069
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 4094
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 4119
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 4144
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 4169
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 4194
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 4219
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 4244
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 4269
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 4294
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 4319
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 4344
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 4369
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 4394
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 4419
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 4444
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 4469
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 4494
  · exact chunk ok36 len36 (by omega) (by omega)
  exact chunk ok37 len37 (by omega) (by omega)

end OMA.AOeisA219023_c2_R1H2R1H1Tab

open OMA.AOeisA219023_c2_R1H2R1H1Tab in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R1_H2_R1.H1 := by
  intro n _ hA hB
  obtain ⟨p, hp⟩ := cover n (by omega) hB
  exact good_sound n p hp
