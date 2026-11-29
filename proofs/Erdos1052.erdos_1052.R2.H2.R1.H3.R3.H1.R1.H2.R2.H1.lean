import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R2
-- Credit: @Hee-San

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2.H1 := by
  intro c hc hpow hcard h225 hle a S b u ha5 hS4 hSsub hSprime heq hbal
  have hu : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    u_eq_aux a c hc (by omega)
  have hb : b = 2 ^ a * c := rfl
  rw [hu, hb] at heq
  have hX : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' fun i _ => by omega
  have hY : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSprime p hp).1.pos
  have hc0 : 0 < c := hc.pos
  set P := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  set X := ∏ p ∈ S, (1 + p)
  set Y := ∏ p ∈ S, p
  set t := 2 ^ a
  have h1 : (1 + t) * (2 * c) * Y ≤ (1 + t) * P * X :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) hX
  have h3 : 0 < c * Y := Nat.mul_pos hc0 hY
  nlinarith
