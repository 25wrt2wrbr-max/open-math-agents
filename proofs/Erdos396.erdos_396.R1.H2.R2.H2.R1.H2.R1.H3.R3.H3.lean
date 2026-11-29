import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3

/-!
A power that fits inside twice the remainder also fits inside 2n,
so its exponent is at most the base-p logarithm of 2n.
-/

-- Credit: @25wrt2wrbr-max

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3.H3 := by
  intro n p j hp hn hle
  have hp1 : 1 < p := hp.one_lt
  have hpow : 0 < p ^ j := pow_pos hp.pos j
  have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have h2n : p ^ j ≤ 2 * n := le_trans hle (Nat.mul_le_mul_left 2 hmod)
  have hn2 : 2 * n ≠ 0 := by omega
  exact (Nat.le_log_iff_pow_le hp1 hn2).2 h2n
