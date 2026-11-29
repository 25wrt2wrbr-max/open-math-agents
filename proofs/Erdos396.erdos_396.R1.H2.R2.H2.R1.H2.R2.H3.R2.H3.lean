import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

/-!
If a prime power divides n + 1, every lower power leaves remainder one less than itself.
-/

-- Credit: @25wrt2wrbr-max

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hdiv j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hpow : 0 < p ^ j := pow_pos hp.pos j
  have hdvd : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hjL) hdiv
  have hmod0 : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hadd : (n + 1) % p ^ j = (n % p ^ j + 1) % p ^ j := by
    simp [Nat.add_mod, Nat.one_mod, hpow]
  have hrem : (n % p ^ j + 1) % p ^ j = 0 := by rw [← hadd, hmod0]
  have hlt : n % p ^ j < p ^ j := Nat.mod_lt n hpow
  have hle : n % p ^ j + 1 ≤ p ^ j := Nat.succ_le_of_lt hlt
  have hd : p ^ j ∣ n % p ^ j + 1 := (Nat.dvd_iff_mod_eq_zero).2 hrem
  have hge : p ^ j ≤ n % p ^ j + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hEq : n % p ^ j + 1 = p ^ j := Nat.le_antisymm hle hge
  have hsub : n % p ^ j = p ^ j - 1 := by omega
  have htwo : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_pow hj1)
  rw [hsub]
  omega
