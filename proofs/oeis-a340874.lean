import OMAStatements.S_oeis_a340874

namespace OMA.Sol340874

open OMA.S_oeis_a340874

def Hp : Finset ℕ := {0, 4, 10, 22, 24, 30, 34, 36, 42, 46, 64, 70, 106, 534}

def Hs : Finset ℕ := {0, 4, 10, 22, 24, 30, 34, 36, 42}

lemma nodvd {q n : ℕ} (hq : 2 ≤ q) (hn : n.Prime) (hlt : q < n) : ¬ q ∣ n := by
  intro hd
  rcases hn.eq_one_or_self_of_dvd q hd with h | h <;> omega

lemma notprime {q n : ℕ} (hq : 2 ≤ q) (hlt : q < n) (hd : q ∣ n) : ¬ n.Prime :=
  fun hn => nodvd hq hn hlt hd

lemma m2 (x : ℕ) (h0 : ¬ 2 ∣ x + 0) : x % 2 = 1 := by omega

lemma m3 (x : ℕ) (h0 : ¬ 3 ∣ x + 0) (h4 : ¬ 3 ∣ x + 4) : x % 3 = 1 := by omega

lemma m5 (x : ℕ) (h0 : ¬ 5 ∣ x + 0) (h4 : ¬ 5 ∣ x + 4) (h22 : ¬ 5 ∣ x + 22) (h36 : ¬ 5 ∣ x + 36) : x % 5 = 2 := by omega

lemma m7 (x : ℕ) (h0 : ¬ 7 ∣ x + 0) (h4 : ¬ 7 ∣ x + 4) (h10 : ¬ 7 ∣ x + 10) (h22 : ¬ 7 ∣ x + 22) (h30 : ¬ 7 ∣ x + 30) (h34 : ¬ 7 ∣ x + 34) : x % 7 = 2 := by omega

lemma m11 (x : ℕ) (h0 : ¬ 11 ∣ x + 0) (h4 : ¬ 11 ∣ x + 4) (h10 : ¬ 11 ∣ x + 10) (h24 : ¬ 11 ∣ x + 24) (h30 : ¬ 11 ∣ x + 30) (h34 : ¬ 11 ∣ x + 34) (h36 : ¬ 11 ∣ x + 36) (h42 : ¬ 11 ∣ x + 42) (h106 : ¬ 11 ∣ x + 106) (h534 : ¬ 11 ∣ x + 534) : x % 11 = 6 := by omega

lemma m13 (x : ℕ) (h0 : ¬ 13 ∣ x + 0) (h4 : ¬ 13 ∣ x + 4) (h10 : ¬ 13 ∣ x + 10) (h22 : ¬ 13 ∣ x + 22) (h24 : ¬ 13 ∣ x + 24) (h34 : ¬ 13 ∣ x + 34) (h42 : ¬ 13 ∣ x + 42) (h46 : ¬ 13 ∣ x + 46) (h64 : ¬ 13 ∣ x + 64) (h70 : ¬ 13 ∣ x + 70) (h106 : ¬ 13 ∣ x + 106) (h534 : ¬ 13 ∣ x + 534) : x % 13 = 7 := by omega

lemma gaps_dec : ∀ j < 43, j ∉ Hs →
    (5077 + j) % 2 = 0 ∨ (5077 + j) % 3 = 0 ∨ (5077 + j) % 5 = 0 ∨ (5077 + j) % 7 = 0 ∨
      (5077 + j) % 11 = 0 ∨ (5077 + j) % 13 = 0 := by
  decide

lemma Hs_sub : ∀ j ∈ Hs, j ∈ Hp := by decide

lemma res2 (x : ℕ) (hx : 50 ≤ x) (p0 : (x + 0).Prime) : x % 2 = 1 :=
  m2 x (nodvd (by norm_num) p0 (by omega))

lemma res3 (x : ℕ) (hx : 50 ≤ x) (p0 : (x + 0).Prime) (p4 : (x + 4).Prime) : x % 3 = 1 :=
  m3 x (nodvd (by norm_num) p0 (by omega)) (nodvd (by norm_num) p4 (by omega))

lemma res5 (x : ℕ) (hx : 50 ≤ x) (p0 : (x + 0).Prime) (p4 : (x + 4).Prime) (p22 : (x + 22).Prime) (p36 : (x + 36).Prime) : x % 5 = 2 :=
  m5 x (nodvd (by norm_num) p0 (by omega)) (nodvd (by norm_num) p4 (by omega)) (nodvd (by norm_num) p22 (by omega)) (nodvd (by norm_num) p36 (by omega))

lemma res7 (x : ℕ) (hx : 50 ≤ x) (p0 : (x + 0).Prime) (p4 : (x + 4).Prime) (p10 : (x + 10).Prime) (p22 : (x + 22).Prime) (p30 : (x + 30).Prime) (p34 : (x + 34).Prime) : x % 7 = 2 :=
  m7 x (nodvd (by norm_num) p0 (by omega)) (nodvd (by norm_num) p4 (by omega)) (nodvd (by norm_num) p10 (by omega)) (nodvd (by norm_num) p22 (by omega)) (nodvd (by norm_num) p30 (by omega)) (nodvd (by norm_num) p34 (by omega))

lemma res11 (x : ℕ) (hx : 50 ≤ x) (p0 : (x + 0).Prime) (p4 : (x + 4).Prime) (p10 : (x + 10).Prime) (p24 : (x + 24).Prime) (p30 : (x + 30).Prime) (p34 : (x + 34).Prime) (p36 : (x + 36).Prime) (p42 : (x + 42).Prime) (p106 : (x + 106).Prime) (p534 : (x + 534).Prime) : x % 11 = 6 :=
  m11 x (nodvd (by norm_num) p0 (by omega)) (nodvd (by norm_num) p4 (by omega)) (nodvd (by norm_num) p10 (by omega)) (nodvd (by norm_num) p24 (by omega)) (nodvd (by norm_num) p30 (by omega)) (nodvd (by norm_num) p34 (by omega)) (nodvd (by norm_num) p36 (by omega)) (nodvd (by norm_num) p42 (by omega)) (nodvd (by norm_num) p106 (by omega)) (nodvd (by norm_num) p534 (by omega))

lemma res13 (x : ℕ) (hx : 50 ≤ x) (p0 : (x + 0).Prime) (p4 : (x + 4).Prime) (p10 : (x + 10).Prime) (p22 : (x + 22).Prime) (p24 : (x + 24).Prime) (p34 : (x + 34).Prime) (p42 : (x + 42).Prime) (p46 : (x + 46).Prime) (p64 : (x + 64).Prime) (p70 : (x + 70).Prime) (p106 : (x + 106).Prime) (p534 : (x + 534).Prime) : x % 13 = 7 :=
  m13 x (nodvd (by norm_num) p0 (by omega)) (nodvd (by norm_num) p4 (by omega)) (nodvd (by norm_num) p10 (by omega)) (nodvd (by norm_num) p22 (by omega)) (nodvd (by norm_num) p24 (by omega)) (nodvd (by norm_num) p34 (by omega)) (nodvd (by norm_num) p42 (by omega)) (nodvd (by norm_num) p46 (by omega)) (nodvd (by norm_num) p64 (by omega)) (nodvd (by norm_num) p70 (by omega)) (nodvd (by norm_num) p106 (by omega)) (nodvd (by norm_num) p534 (by omega))

lemma gap_np (x j : ℕ) (hx : 50 ≤ x) (hj : j < 43)
    (r2 : x % 2 = 1) (r3 : x % 3 = 1) (r5 : x % 5 = 2) (r7 : x % 7 = 2) (r11 : x % 11 = 6)
    (r13 : x % 13 = 7)
    (h : (5077 + j) % 2 = 0 ∨ (5077 + j) % 3 = 0 ∨ (5077 + j) % 5 = 0 ∨ (5077 + j) % 7 = 0 ∨
      (5077 + j) % 11 = 0 ∨ (5077 + j) % 13 = 0) : ¬ (x + j).Prime := by
  rcases h with h | h | h | h | h | h
  · clear r3 r5 r7 r11 r13
    exact notprime (q := 2) (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · clear r2 r5 r7 r11 r13
    exact notprime (q := 3) (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · clear r2 r3 r7 r11 r13
    exact notprime (q := 5) (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · clear r2 r3 r5 r11 r13
    exact notprime (q := 7) (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · clear r2 r3 r5 r7 r13
    exact notprime (q := 11) (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  · clear r2 r3 r5 r7 r11
    exact notprime (q := 13) (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))

lemma window (x : ℕ) (hx : 50 ≤ x) (hp : ∀ h ∈ Hp, (x + h).Prime) :
    ∀ j < 43, ((x + j).Prime ↔ j ∈ Hs) := by
  have p0 : (x + 0).Prime := hp 0 (by simp [Hp])
  have p4 : (x + 4).Prime := hp 4 (by simp [Hp])
  have p10 : (x + 10).Prime := hp 10 (by simp [Hp])
  have p22 : (x + 22).Prime := hp 22 (by simp [Hp])
  have p24 : (x + 24).Prime := hp 24 (by simp [Hp])
  have p30 : (x + 30).Prime := hp 30 (by simp [Hp])
  have p34 : (x + 34).Prime := hp 34 (by simp [Hp])
  have p36 : (x + 36).Prime := hp 36 (by simp [Hp])
  have p42 : (x + 42).Prime := hp 42 (by simp [Hp])
  have p46 : (x + 46).Prime := hp 46 (by simp [Hp])
  have p64 : (x + 64).Prime := hp 64 (by simp [Hp])
  have p70 : (x + 70).Prime := hp 70 (by simp [Hp])
  have p106 : (x + 106).Prime := hp 106 (by simp [Hp])
  have p534 : (x + 534).Prime := hp 534 (by simp [Hp])
  have r2 := res2 x hx p0
  have r3 := res3 x hx p0 p4
  have r5 := res5 x hx p0 p4 p22 p36
  have r7 := res7 x hx p0 p4 p10 p22 p30 p34
  have r11 := res11 x hx p0 p4 p10 p24 p30 p34 p36 p42 p106 p534
  have r13 := res13 x hx p0 p4 p10 p22 p24 p34 p42 p46 p64 p70 p106 p534
  intro j hj
  by_cases hjH : j ∈ Hs
  · exact iff_of_true (hp j (Hs_sub j hjH)) hjH
  · exact iff_of_false (gap_np x j hx hj r2 r3 r5 r7 r11 r13 (gaps_dec j hj hjH)) hjH

lemma Hp_card : Hp.card = 14 := by decide

lemma adm : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ Hp, h % p ≠ r := by
  intro p hp
  rcases Nat.lt_or_ge p 17 with hlt | hge
  · interval_cases p <;> first
      | (norm_num at hp; done)
      | exact ⟨1, by norm_num, by decide⟩
      | exact ⟨2, by norm_num, by decide⟩
      | exact ⟨3, by norm_num, by decide⟩
      | exact ⟨5, by norm_num, by decide⟩
      | exact ⟨6, by norm_num, by decide⟩
  · have hcard : (Hp.image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      calc (Hp.image (· % p)).card ≤ Hp.card := Finset.card_image_le
        _ = 14 := Hp_card
        _ < p := by omega
    obtain ⟨r, hr, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨r, Finset.mem_range.mp hr, fun h hh heq => hnot ?_⟩
    exact Finset.mem_image.mpr ⟨h, hh, heq⟩

lemma count_shift (x : ℕ) (hw : ∀ j < 43, ((x + j).Prime ↔ j ∈ Hs)) (m : ℕ) (hm : m ≤ 42) :
    Nat.count Nat.Prime (x + m) =
      Nat.count Nat.Prime x + ((Finset.range m).filter (· ∈ Hs)).card := by
  rw [Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro k hk
  exact hw k (by simp at hk; omega)

lemma nth_at (x : ℕ) (hw : ∀ j < 43, ((x + j).Prime ↔ j ∈ Hs)) (m i : ℕ) (hm : m ≤ 42)
    (hmem : m ∈ Hs) (hi : ((Finset.range m).filter (· ∈ Hs)).card = i) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime x + i) = x + m := by
  have hc := count_shift x hw m hm
  rw [hi] at hc
  rw [← hc]
  exact Nat.nth_count ((hw m (by omega)).mpr hmem)

lemma matrix_eq (x : ℕ) (hw : ∀ j < 43, ((x + j).Prime ↔ j ∈ Hs)) :
    primeMatrix (Nat.count Nat.Prime x + 1) = pattern x := by
  have e0 : Nat.nth Nat.Prime (Nat.count Nat.Prime x) = x := by
    simpa using nth_at x hw 0 0 (by norm_num) (by decide) (by decide)
  have e1 := nth_at x hw 4 1 (by norm_num) (by decide) (by decide)
  have e2 := nth_at x hw 10 2 (by norm_num) (by decide) (by decide)
  have e3 := nth_at x hw 22 3 (by norm_num) (by decide) (by decide)
  have e4 := nth_at x hw 24 4 (by norm_num) (by decide) (by decide)
  have e5 := nth_at x hw 30 5 (by norm_num) (by decide) (by decide)
  have e6 := nth_at x hw 34 6 (by norm_num) (by decide) (by decide)
  have e7 := nth_at x hw 36 7 (by norm_num) (by decide) (by decide)
  have e8 := nth_at x hw 42 8 (by norm_num) (by decide) (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primeMatrix, pattern, e0, e1, e2, e3, e4, e5, e6, e7, e8]

theorem part1 (htup : primeTuples) :
    ({k : ℕ | 0 < k ∧ ∃ x : ℕ, primeMatrix k = pattern x} : Set ℕ).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨x, hxB, hxp⟩ := htup Hp adm (max 50 (Nat.nth Nat.Prime N))
  have hx50 : 50 ≤ x := by omega
  have hw := window x hx50 hxp
  have hmem : Nat.count Nat.Prime x + 1 ∈
      ({k : ℕ | 0 < k ∧ ∃ x : ℕ, primeMatrix k = pattern x} : Set ℕ) :=
    ⟨by omega, x, matrix_eq x hw⟩
  have hle := hN hmem
  have h1 : N ≤ Nat.count Nat.Prime x := by
    have hnx : Nat.nth Nat.Prime N ≤ x := by omega
    have := Nat.count_monotone Nat.Prime hnx
    rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at this
  omega

theorem part2 : ∀ k x : ℕ, 0 < k → primeMatrix k = pattern x →
    (primeMatrix k).det = (12 : ℤ) ^ 2 := by
  intro k x _ h
  rw [h]
  simp [pattern, Matrix.det_fin_three]
  ring

end OMA.Sol340874

theorem OMA.solution : type_of% @OMA.S_oeis_a340874.main :=
  ⟨OMA.Sol340874.part1, OMA.Sol340874.part2⟩
