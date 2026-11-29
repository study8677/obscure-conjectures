import A400778.PlanarDuality

namespace A400778

/-!
# Link 5: Resolution of All 6 OEIS A400778 Conjectures

From the Master Theorem (`T_master`):
  `(T m n : Int) = 4 ^ evenIntCount m n * det (oddIntLaplacian m n)`
we deduce all 6 conjectures of OEIS A400778 (Karan Sharma, Nov 23, 2026):
1. `T_two_eq`: `T 2 k = 4 ^ (k - 1)` for `k ≥ 1` (and `T_one_left`: `T 1 k = 1`).
2. `T_three_eq`: `T 3 k = 4 ^ (k - 1) * a001353 k` for `k ≥ 1`.
3. `T_four_rec`: `T 4 k = 64 * T 4 (k - 1) - 512 * T 4 (k - 2)` for `k ≥ 3`.
4. `T_five_rec`: `T 5 k = 256 * T 5 (k - 1) - 11776 * T 5 (k - 2) + 65536 * T 5 (k - 3) - 65536 * T 5 (k - 4)` for `k ≥ 5`.
5. `T_six_rec`: `T 6 k = 1024 * T 6 (k - 1) - 237568 * T 6 (k - 2) + 12582912 * T 6 (k - 3) - 150994944 * T 6 (k - 4)` for `k ≥ 5`.
6. `T_upper_bound` & `T_upper_bound_eq_iff`: `T m n ≤ 4 ^ ((m - 1) * (n - 1))`, with equality iff `m ≤ 2 ∨ n ≤ 2`.
-/

/-! ### Section 1: Conjecture 6 (Universal Upper Bound & Equality Characterization), `T_one_left`, and Conjecture 1 (`T_two_eq`) -/

theorem length_le_of_inj_mem {α β : Type} [DecidableEq β]
    {la : List α} {lb : List β} (hnda : la.Nodup) (f : α → β)
    (hmem : ∀ a ∈ la, f a ∈ lb)
    (hinj : ∀ a1 ∈ la, ∀ a2 ∈ la, f a1 = f a2 → a1 = a2) :
    la.length ≤ lb.length := by
  induction la generalizing lb with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnda
    have hfa_mem : f a ∈ lb := hmem a (by simp)
    have ih' := ih has_nd (lb := lb.erase (f a))
      (fun x hx => by
        have hne : f x ≠ f a := fun heq => ha_not (hinj x (by simp [hx]) a (by simp) heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hmem x (by simp [hx])))
      (fun x1 hx1 x2 hx2 h => hinj x1 (by simp [hx1]) x2 (by simp [hx2]) h)
    have herase : (lb.erase (f a)).length + 1 = lb.length := by
      rw [List.length_erase_of_mem hfa_mem]
      have hpos : 0 < lb.length := List.length_pos_of_mem hfa_mem
      omega
    simp only [List.length_cons]; omega

/-- Diagonal-neighbor adjacency predicate inside `O_int(m, n)`. -/
def oddIntDiagAdj (m n : Nat) (i j : Fin (oddIntList m n).length) : Bool :=
  let vi := (oddIntList m n)[i]; let vj := (oddIntList m n)[j]
  let Ri := gridR m n vi.castSucc; let Ci := gridC m n vi.castSucc
  let Rj := gridR m n vj.castSucc; let Cj := gridC m n vj.castSucc
  decide (i ≠ j ∧ (Ri + 1 = Rj ∨ Rj + 1 = Ri) ∧ (Ci + 1 = Cj ∨ Cj + 1 = Ci))

/-- Count of internal diagonal neighbors of `v_i ∈ O_int(m, n)` is at most `4`. -/
theorem oddIntDiagAdj_count_le_four (m n : Nat) (i : Fin (oddIntList m n).length) :
    ((finList (oddIntList m n).length).filter (oddIntDiagAdj m n i)).length ≤ 4 := by
  let vi := (oddIntList m n)[i]
  let Ri := gridR m n vi.castSucc; let Ci := gridC m n vi.castSucc
  let quad : Fin (oddIntList m n).length → Fin 4 := fun j =>
    let vj := (oddIntList m n)[j]
    let Rj := gridR m n vj.castSucc; let Cj := gridC m n vj.castSucc
    ⟨2 * (if Ri + 1 = Rj then 1 else 0) + (if Ci + 1 = Cj then 1 else 0), by split <;> split <;> omega⟩
  have hle := length_le_of_inj_mem (nodup_filter (nodup_finList (oddIntList m n).length) (oddIntDiagAdj m n i))
    (lb := finList 4) quad (fun _ _ => mem_finList _) (by
      intro j1 hj1 j2 hj2 hq
      have h1 := of_decide_eq_true (List.mem_filter.mp hj1).2
      have h2 := of_decide_eq_true (List.mem_filter.mp hj2).2
      have hqv : (quad j1).val = (quad j2).val := congrArg Fin.val hq
      dsimp only [quad] at hqv
      let R1 := gridR m n ((oddIntList m n)[j1]).castSucc
      let C1 := gridC m n ((oddIntList m n)[j1]).castSucc
      let R2 := gridR m n ((oddIntList m n)[j2]).castSucc
      let C2 := gridC m n ((oddIntList m n)[j2]).castSucc
      change i ≠ j1 ∧ (Ri + 1 = R1 ∨ R1 + 1 = Ri) ∧ (Ci + 1 = C1 ∨ C1 + 1 = Ci) at h1
      change i ≠ j2 ∧ (Ri + 1 = R2 ∨ R2 + 1 = Ri) ∧ (Ci + 1 = C2 ∨ C2 + 1 = Ci) at h2
      let x1 := if Ri + 1 = R1 then 1 else 0
      let y1 := if Ci + 1 = C1 then 1 else 0
      let x2 := if Ri + 1 = R2 then 1 else 0
      let y2 := if Ci + 1 = C2 then 1 else 0
      have hxy : 2 * x1 + y1 = 2 * x2 + y2 := hqv
      have hx1 : x1 ≤ 1 := by dsimp only [x1]; split <;> omega
      have hy1 : y1 ≤ 1 := by dsimp only [y1]; split <;> omega
      have hx2 : x2 ≤ 1 := by dsimp only [x2]; split <;> omega
      have hy2 : y2 ≤ 1 := by dsimp only [y2]; split <;> omega
      have hxeq : x1 = x2 := by omega
      have hyeq : y1 = y2 := by omega
      have hRC : R1 = R2 ∧ C1 = C2 := by
        constructor
        · dsimp only [x1, x2] at hxeq
          by_cases ha1 : Ri + 1 = R1 <;> by_cases ha2 : Ri + 1 = R2
          · omega
          · rw [ite_eq_left ha1, ite_eq_right ha2] at hxeq; omega
          · rw [ite_eq_right ha1, ite_eq_left ha2] at hxeq; omega
          · omega
        · dsimp only [y1, y2] at hyeq
          by_cases hb1 : Ci + 1 = C1 <;> by_cases hb2 : Ci + 1 = C2
          · omega
          · rw [ite_eq_left hb1, ite_eq_right hb2] at hyeq; omega
          · rw [ite_eq_right hb1, ite_eq_left hb2] at hyeq; omega
          · omega
      have hv : (oddIntList m n)[j1] = (oddIntList m n)[j2] := by
        apply Fin.ext
        change ((oddIntList m n)[j1]).castSucc.val = ((oddIntList m n)[j2]).castSucc.val
        rw [← gridV_reconstruct m n ((oddIntList m n)[j1]).castSucc,
            ← gridV_reconstruct m n ((oddIntList m n)[j2]).castSucc]
        exact congrArg Fin.val (gridV_eq_of_eq m n hRC.1 hRC.2)
      exact Fin.ext (list_nodup_getElem_inj (nodup_oddIntList m n) j1.isLt j2.isLt hv))
  rw [length_finList] at hle; exact hle

/-- Weight matrix `W_O` on `O_int(m, n) ∪ {root}` whose out-Laplacian equals `oddIntLaplacian m n`,
    with constant total out-degree `4` at every vertex. -/
def oddIntAdjWeight (m n : Nat) (i : Fin (oddIntList m n).length)
    (t : Fin ((oddIntList m n).length + 1)) : Nat :=
  if h : t.val < (oddIntList m n).length then
    if oddIntDiagAdj m n i ⟨t.val, h⟩ then 1 else 0
  else
    4 - ((finList (oddIntList m n).length).filter (oddIntDiagAdj m n i)).length

theorem oddIntAdjWeight_castSucc (m n : Nat) (i j : Fin (oddIntList m n).length) :
    oddIntAdjWeight m n i j.castSucc = if oddIntDiagAdj m n i j then 1 else 0 := by
  unfold oddIntAdjWeight
  have hlt : j.castSucc.val < (oddIntList m n).length := j.isLt
  rw [dite_eq_left hlt]
  have heq : oddIntDiagAdj m n i ⟨j.castSucc.val, hlt⟩ = oddIntDiagAdj m n i j :=
    congrArg (oddIntDiagAdj m n i) (Fin.ext rfl)
  cases h : oddIntDiagAdj m n i j
  · rw [ite_eq_right (by rw [heq, h]; exact Bool.false_ne_true), ite_eq_right Bool.false_ne_true]
  · rw [ite_eq_left (heq.trans h), ite_eq_left rfl]

theorem oddIntAdjWeight_loopless (m n : Nat) (i : Fin (oddIntList m n).length) :
    oddIntAdjWeight m n i i.castSucc = 0 := by
  rw [oddIntAdjWeight_castSucc]
  have hf : oddIntDiagAdj m n i i = false := by
    unfold oddIntDiagAdj; exact decide_eq_false (fun h => h.1 rfl)
  rw [ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]

theorem oddIntAdjWeight_sum_eq_four (m n : Nat) (i : Fin (oddIntList m n).length) :
    finSum (R := Int) (fun t : Fin ((oddIntList m n).length + 1) => (oddIntAdjWeight m n i t : Int)) = 4 := by
  let k := (oddIntList m n).length
  change CRing.add (finSum (R := Int) (fun j : Fin k => (oddIntAdjWeight m n i j.castSucc : Int)))
                   (oddIntAdjWeight m n i (Fin.last k) : Int) = 4
  have hcast : finSum (R := Int) (fun j : Fin k => (oddIntAdjWeight m n i j.castSucc : Int)) =
               (((finList k).filter (oddIntDiagAdj m n i)).length : Int) := by
    have hfn : ∀ j : Fin k, (oddIntAdjWeight m n i j.castSucc : Int) =
               if oddIntDiagAdj m n i j then (1 : Int) else 0 := by
      intro j; rw [oddIntAdjWeight_castSucc]
      cases oddIntDiagAdj m n i j <;> rfl
    rw [finSum_congr hfn, ← listSum_finList]
    have hcount : ∀ {α : Type} (l : List α) (p : α → Bool),
        listSum (R := Int) (l.map (fun x => if p x then (1 : Int) else 0)) = ((l.filter p).length : Int) := by
      intro α l p
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons, listSum]
        cases p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (0 : Int) + listSum (R := Int) _ = _; rw [Int.zero_add]; exact ih
        · simp only [↓reduceIte, List.length_cons]
          change (1 : Int) + listSum (R := Int) _ = (((xs.filter p).length + 1 : Nat) : Int)
          rw [ih]; omega
    exact hcount (finList k) (oddIntDiagAdj m n i)
  have hlast : (oddIntAdjWeight m n i (Fin.last k) : Int) =
               ((4 - ((finList k).filter (oddIntDiagAdj m n i)).length : Nat) : Int) := by
    unfold oddIntAdjWeight
    have hnot : ¬((Fin.last k).val < k) := by simp
    rw [dite_eq_right hnot]
  rw [hcast, hlast]
  have hle : ((finList k).filter (oddIntDiagAdj m n i)).length ≤ 4 := oddIntDiagAdj_count_le_four m n i
  change (((finList k).filter (oddIntDiagAdj m n i)).length : Int) +
         ((4 - ((finList k).filter (oddIntDiagAdj m n i)).length : Nat) : Int) = 4
  omega

theorem outLaplacian_oddIntAdjWeight (m n : Nat) :
    outLaplacian (oddIntAdjWeight m n) = oddIntLaplacian m n := by
  funext i j
  unfold outLaplacian oddIntLaplacian
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact oddIntAdjWeight_sum_eq_four m n i
  · rw [ite_eq_right hij, ite_eq_right hij, oddIntAdjWeight_castSucc]
    unfold oddIntDiagAdj
    by_cases hadj : (gridR m n ((oddIntList m n)[i]).castSucc + 1 = gridR m n ((oddIntList m n)[j]).castSucc ∨
                     gridR m n ((oddIntList m n)[j]).castSucc + 1 = gridR m n ((oddIntList m n)[i]).castSucc) ∧
                    (gridC m n ((oddIntList m n)[i]).castSucc + 1 = gridC m n ((oddIntList m n)[j]).castSucc ∨
                     gridC m n ((oddIntList m n)[j]).castSucc + 1 = gridC m n ((oddIntList m n)[i]).castSucc)
    · rw [ite_eq_left (decide_eq_true ⟨hij, hadj⟩), ite_eq_left hadj]; rfl
    · rw [ite_eq_right (by rw [decide_eq_false (fun (h : _ ∧ _) => hadj h.2)]; exact Bool.false_ne_true), ite_eq_right hadj]; rfl

theorem evenIntCount_add_oddIntList_length (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    evenIntCount m n + (oddIntList m n).length = (m - 1) * (n - 1) := by
  rw [oddIntList_length m n hm hn]; unfold evenIntCount; omega

/-- **Conjecture 6a (Universal Upper Bound)**:
    `T m n ≤ 4 ^ ((m - 1) * (n - 1))` for all `m, n ≥ 1`. -/
theorem T_upper_bound (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    T m n ≤ 4 ^ ((m - 1) * (n - 1)) := by
  suffices hInt : (T m n : Int) ≤ (4 : Int) ^ ((m - 1) * (n - 1)) by
    have hcast : ((4 ^ ((m - 1) * (n - 1)) : Nat) : Int) = (4 : Int) ^ ((m - 1) * (n - 1)) := by
      induction (m - 1) * (n - 1) with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
    rw [← hcast] at hInt; exact Int.ofNat_le.mp hInt
  rw [T_master m n hm hn, ← outLaplacian_oddIntAdjWeight m n]
  have hle := (det_outLaplacian_le_pow 4 (oddIntAdjWeight m n)
    (oddIntAdjWeight_loopless m n) (oddIntAdjWeight_sum_eq_four m n)).2
  have hpos : (0 : Int) ≤ (4 : Int) ^ evenIntCount m n := by
    have h := int_pow_pos (4 : Int) (by omega) (evenIntCount m n); omega
  calc (4 : Int) ^ evenIntCount m n * det (outLaplacian (oddIntAdjWeight m n))
      ≤ (4 : Int) ^ evenIntCount m n * (4 : Int) ^ (oddIntList m n).length := Int.mul_le_mul_of_nonneg_left hle hpos
    _ = (4 : Int) ^ (evenIntCount m n + (oddIntList m n).length) := (Int.pow_add 4 _ _).symm
    _ = (4 : Int) ^ ((m - 1) * (n - 1)) := by rw [evenIntCount_add_oddIntList_length m n hm hn]

/-- **Conjecture 6b (Exact Equality Characterization)**:
    `T m n = 4 ^ ((m - 1) * (n - 1)) ↔ m ≤ 2 ∨ n ≤ 2` for all `m, n ≥ 1`. -/
theorem T_upper_bound_eq_iff (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    T m n = 4 ^ ((m - 1) * (n - 1)) ↔ m ≤ 2 ∨ n ≤ 2 := by
  have hpow_cast : ∀ k : Nat, ((4 ^ k : Nat) : Int) = (4 : Int) ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ r ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
  constructor
  · intro heq
    by_cases h3 : m ≤ 2 ∨ n ≤ 2
    · exact h3
    · exfalso
      have hm3 : 3 ≤ m := by omega
      have hn3 : 3 ≤ n := by omega
      -- Both `(1, 2)` and `(2, 1)` belong to `oddIntList m n` and form a 2-cycle!
      have mkV : ∀ (R C : Nat), 0 < R → R < m → 0 < C → C < n → (R + C) % 2 = 1 →
          ∃ i : Fin (oddIntList m n).length,
            gridR m n ((oddIntList m n)[i]).castSucc = R ∧
            gridC m n ((oddIntList m n)[i]).castSucc = C := by
        intro R C hR0 hRm hC0 hCn hodd
        have hne0 : ¬(R = 0 ∧ C = 0) := by omega
        have hlt : (gridV m n R C (by omega) (by omega)).val < gridN m n := by
          unfold gridV; rw [ite_eq_right hne0]; dsimp only
          have h1 : R * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
          have h3 := gridN_succ m n
          have h4 : 1 * (n + 1) ≤ R * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          rw [Nat.one_mul] at h4; omega
        let v : Fin (gridN m n) := ⟨(gridV m n R C (by omega) (by omega)).val, hlt⟩
        have hv_cast : v.castSucc = gridV m n R C (by omega) (by omega) := Fin.ext rfl
        have hd := gridV_decode m n R C (by omega) (by omega)
        have hv_mem : v ∈ oddIntList m n := by
          rw [mem_oddIntList, hv_cast, hd.1, hd.2]; exact ⟨hR0, hRm, hC0, hCn, hodd⟩
        rcases List.getElem_of_mem hv_mem with ⟨idx, hidx, hget⟩
        refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
        · change gridR m n ((oddIntList m n)[idx]'hidx).castSucc = R; rw [hget, hv_cast]; exact hd.1
        · change gridC m n ((oddIntList m n)[idx]'hidx).castSucc = C; rw [hget, hv_cast]; exact hd.2
      rcases mkV 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨i12, hR12, hC12⟩
      rcases mkV 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨i21, hR21, hC21⟩
      have hne12 : i12 ≠ i21 := fun h => by rw [h, hR21] at hR12; omega
      let k := (oddIntList m n).length
      have hex_out : ∀ x : Fin k, ∃ t : Fin (k + 1), 0 < oddIntAdjWeight m n x t := by
        intro x
        apply Classical.byContradiction
        intro hno
        have hall0 : ∀ t : Fin (k + 1), (oddIntAdjWeight m n x t : Int) = CRing.zero := by
          intro t
          have h0 : oddIntAdjWeight m n x t = 0 := by
            by_cases hp : 0 < oddIntAdjWeight m n x t
            · exact False.elim (hno ⟨t, hp⟩)
            · omega
          rw [h0]; rfl
        have hsum := oddIntAdjWeight_sum_eq_four m n x
        rw [finSum_congr hall0, finSum_zero] at hsum
        exact absurd hsum (by decide)
      let f0 : Fin k → Fin (k + 1) := fun x =>
        if x = i12 then i21.castSucc else if x = i21 then i12.castSucc else Classical.choose (hex_out x)
      -- `f0` is NOT an arborescence (2-cycle `i12 ↔ i21`)!
      have hf0_not_arb : isArb f0 = false := by
        have hstep : ∀ s : Nat,
            reachesRootAux f0 s i12.castSucc = false ∧
            reachesRootAux f0 s i21.castSucc = false := by
          intro s
          induction s with
          | zero =>
            constructor
            · unfold reachesRootAux; exact decide_eq_false (fun h => by have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv; have := i12.isLt; omega)
            · unfold reachesRootAux; exact decide_eq_false (fun h => by have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv; have := i21.isLt; omega)
          | succ r ih =>
            constructor
            · unfold reachesRootAux; simp only [Fin.val_castSucc]; rw [dite_eq_left i12.isLt]
              have heq' : (⟨i12.val, i12.isLt⟩ : Fin k) = i12 := Fin.ext rfl
              rw [heq']; dsimp only [f0]; rw [ite_eq_left rfl]; exact ih.2
            · unfold reachesRootAux; simp only [Fin.val_castSucc]; rw [dite_eq_left i21.isLt]
              have heq' : (⟨i21.val, i21.isLt⟩ : Fin k) = i21 := Fin.ext rfl
              rw [heq']; dsimp only [f0]; rw [ite_eq_right hne12.symm, ite_eq_left rfl]; exact ih.1
        unfold isArb
        rw [List.all_eq_false]
        refine ⟨i12, mem_finList _, ?_⟩
        unfold reachesRoot; rw [(hstep k).1]; exact Bool.false_ne_true
      have hf0_pos : (0 : Int) < funWeight (oddIntAdjWeight m n) f0 := by
        unfold funWeight
        have hpos_all : ∀ {r : Nat} (g : Fin r → Int), (∀ x, 0 < g x) → 0 < finProd g := by
          intro r g hg; induction r with
          | zero => exact Int.zero_lt_one
          | succ s ih =>
            change 0 < finProd (fun x : Fin s => g x.castSucc) * g (Fin.last s)
            exact Int.mul_pos (ih (fun x => g x.castSucc) (fun x => hg x.castSucc)) (hg (Fin.last s))
        apply hpos_all; intro x
        dsimp only [f0]
        by_cases hx1 : x = i12
        · rw [ite_eq_left hx1, hx1, oddIntAdjWeight_castSucc]
          have htrue : oddIntDiagAdj m n i12 i21 = true := by
            unfold oddIntDiagAdj
            have hadj : i12 ≠ i21 ∧
                (gridR m n ((oddIntList m n)[i12]).castSucc + 1 = gridR m n ((oddIntList m n)[i21]).castSucc ∨
                 gridR m n ((oddIntList m n)[i21]).castSucc + 1 = gridR m n ((oddIntList m n)[i12]).castSucc) ∧
                (gridC m n ((oddIntList m n)[i12]).castSucc + 1 = gridC m n ((oddIntList m n)[i21]).castSucc ∨
                 gridC m n ((oddIntList m n)[i21]).castSucc + 1 = gridC m n ((oddIntList m n)[i12]).castSucc) := by
              rw [hR12, hC12, hR21, hC21]; exact ⟨hne12, Or.inl rfl, Or.inr rfl⟩
            exact decide_eq_true hadj
          rw [ite_eq_left htrue]; decide
        · rw [ite_eq_right hx1]
          by_cases hx2 : x = i21
          · rw [ite_eq_left hx2, hx2, oddIntAdjWeight_castSucc]
            have htrue : oddIntDiagAdj m n i21 i12 = true := by
              unfold oddIntDiagAdj
              have hadj : i21 ≠ i12 ∧
                  (gridR m n ((oddIntList m n)[i21]).castSucc + 1 = gridR m n ((oddIntList m n)[i12]).castSucc ∨
                   gridR m n ((oddIntList m n)[i12]).castSucc + 1 = gridR m n ((oddIntList m n)[i21]).castSucc) ∧
                  (gridC m n ((oddIntList m n)[i21]).castSucc + 1 = gridC m n ((oddIntList m n)[i12]).castSucc ∨
                   gridC m n ((oddIntList m n)[i12]).castSucc + 1 = gridC m n ((oddIntList m n)[i21]).castSucc) := by
                rw [hR12, hC12, hR21, hC21]; exact ⟨hne12.symm, Or.inr rfl, Or.inl rfl⟩
              exact decide_eq_true hadj
            rw [ite_eq_left htrue]; decide
          · rw [ite_eq_right hx2]
            have hspec := Classical.choose_spec (hex_out x)
            omega
      have hlt := det_outLaplacian_lt_pow_of_cycle 4 (oddIntAdjWeight m n)
        (oddIntAdjWeight_loopless m n) (oddIntAdjWeight_sum_eq_four m n) f0 hf0_not_arb hf0_pos
      have hTlt : (T m n : Int) < (4 : Int) ^ ((m - 1) * (n - 1)) := by
        rw [T_master m n hm hn, ← outLaplacian_oddIntAdjWeight m n]
        have hpos : (0 : Int) < (4 : Int) ^ evenIntCount m n := int_pow_pos (4 : Int) (by omega) _
        calc (4 : Int) ^ evenIntCount m n * det (outLaplacian (oddIntAdjWeight m n))
            < (4 : Int) ^ evenIntCount m n * (4 : Int) ^ (oddIntList m n).length := Int.mul_lt_mul_of_pos_left hlt hpos
          _ = (4 : Int) ^ (evenIntCount m n + (oddIntList m n).length) := (Int.pow_add 4 _ _).symm
          _ = (4 : Int) ^ ((m - 1) * (n - 1)) := by rw [evenIntCount_add_oddIntList_length m n hm hn]
      have hTeq : (T m n : Int) = (4 : Int) ^ ((m - 1) * (n - 1)) := by
        rw [← hpow_cast]; exact congrArg Int.ofNat heq
      omega
  · intro hle2
    suffices hInt : (T m n : Int) = (4 : Int) ^ ((m - 1) * (n - 1)) by
      rw [← hpow_cast] at hInt; exact Int.ofNat.inj hInt
    rw [T_master m n hm hn]
    have hdiag : oddIntLaplacian m n = matSmul (4 : Int) (matId (oddIntList m n).length) := by
      funext i j
      unfold oddIntLaplacian matSmul matId
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · rw [ite_eq_right hij, ite_eq_right hij]
        have hi := (mem_oddIntList m n ((oddIntList m n)[i])).mp (List.getElem_mem i.isLt)
        have hj := (mem_oddIntList m n ((oddIntList m n)[j])).mp (List.getElem_mem j.isLt)
        have hnot : ¬((gridR m n ((oddIntList m n)[i]).castSucc + 1 = gridR m n ((oddIntList m n)[j]).castSucc ∨
                       gridR m n ((oddIntList m n)[j]).castSucc + 1 = gridR m n ((oddIntList m n)[i]).castSucc) ∧
                      (gridC m n ((oddIntList m n)[i]).castSucc + 1 = gridC m n ((oddIntList m n)[j]).castSucc ∨
                       gridC m n ((oddIntList m n)[j]).castSucc + 1 = gridC m n ((oddIntList m n)[i]).castSucc)) := by
          intro ⟨hR, hC⟩; rcases hle2 with hm2 | hn2 <;> omega
        rw [ite_eq_right hnot]; rfl
    rw [hdiag, det_smul_id, CRing.pow_int, ← Int.pow_add, evenIntCount_add_oddIntList_length m n hm hn]

/-- Base row `m = 1`: `T 1 k = 1` for all `k ≥ 1`. -/
theorem T_one_left (k : Nat) (hk : 1 ≤ k) : T 1 k = 1 := by
  have h := (T_upper_bound_eq_iff 1 k (Nat.le_refl 1) hk).mpr (Or.inl (by omega))
  simpa using h

/-- **Conjecture 1 (OEIS A400778)**: `T 2 k = 4 ^ (k - 1)` for all `k ≥ 1`. -/
theorem T_two_eq (k : Nat) (hk : 1 ≤ k) : T 2 k = 4 ^ (k - 1) := by
  have h := (T_upper_bound_eq_iff 2 k (by omega) hk).mpr (Or.inl (Nat.le_refl 2))
  simpa using h

/-! ### Section 2: Universal Hadamard-Product Recurrence Identity over any `CRing` -/

/-- For any commutative ring `R` and any `p1, p2 : R`, the pointwise (Hadamard) product
    `w k = tridiagSeq 4 p1 k * tridiagSeq 4 p2 k` satisfies the order-4 linear recurrence:
      `w (k + 4) = 16 w (k + 3) - (16 (p1 + p2) - 2 p1 p2) w (k + 2) + 16 p1 p2 w (k + 1) - (p1 p2)^2 w k`. -/
theorem tridiagSeq_hadamard_rec {R : Type} [CRing R] (p1 p2 : R) (k : Nat) :
    let u := tridiagSeq (CRing.ofInt (R := R) 4) p1
    let v := tridiagSeq (CRing.ofInt (R := R) 4) p2
    let w : Nat → R := fun n => CRing.mul (u n) (v n)
    let s := CRing.add p1 p2
    let q := CRing.mul p1 p2
    CRing.add (w (k + 4))
      (CRing.add (CRing.mul (CRing.sub (CRing.mul (CRing.ofInt 16) s) (CRing.mul (CRing.ofInt 2) q)) (w (k + 2)))
                 (CRing.mul (CRing.mul q q) (w k))) =
    CRing.add (CRing.mul (CRing.ofInt 16) (w (k + 3)))
              (CRing.mul (CRing.mul (CRing.ofInt 16) q) (w (k + 1))) := by
  intro u v w s q
  let c4 : R := CRing.ofInt 4
  let c8 : R := CRing.ofInt 8
  let c16 : R := CRing.ofInt 16
  let c32 : R := CRing.ofInt 32
  let c2 : R := CRing.ofInt 2
  have hc44 : CRing.mul c4 c4 = c16 := (CRing.ofInt_mul (R := R) 4 4).symm
  have hc48 : CRing.mul c4 c8 = c32 := (CRing.ofInt_mul (R := R) 4 8).symm
  have hc44_add : CRing.add c4 c4 = c8 := (CRing.ofInt_add (R := R) 4 4).symm
  have hc16_add : CRing.add c16 c16 = c32 := (CRing.ofInt_add (R := R) 16 16).symm
  have hq2 : CRing.add q q = CRing.mul c2 q := by
    have h1 : CRing.add (CRing.ofInt (R := R) 1) (CRing.ofInt 1) = c2 := (CRing.ofInt_add (R := R) 1 1).symm
    rw [← h1, CRing.right_distrib, CRing.ofInt_one, CRing.one_mul]
  let Y : Nat → R := fun n => CRing.add (CRing.mul p2 (CRing.mul (u (n + 1)) (v n)))
                                        (CRing.mul p1 (CRing.mul (u n) (v (n + 1))))
  let Z : Nat → R := fun n => CRing.add (CRing.mul (u (n + 1)) (v n)) (CRing.mul (u n) (v (n + 1)))
  -- Identity (A): `w (n + 2) + 4 * Y n = 16 * w (n + 1) + q * w n`
  have hA : ∀ n, CRing.add (w (n + 2)) (CRing.mul c4 (Y n)) =
                 CRing.add (CRing.mul c16 (w (n + 1))) (CRing.mul q (w n)) := by
    intro n
    have hu : u (n + 2) = CRing.sub (CRing.mul c4 (u (n + 1))) (CRing.mul p1 (u n)) := rfl
    have hv : v (n + 2) = CRing.sub (CRing.mul c4 (v (n + 1))) (CRing.mul p2 (v n)) := rfl
    have hmul : w (n + 2) = CRing.sub (CRing.add (CRing.mul c16 (w (n + 1))) (CRing.mul q (w n)))
                                      (CRing.mul c4 (Y n)) := by
      dsimp only [w, Y, q]
      rw [hu, hv, CRing.sub_mul, CRing.mul_sub, CRing.mul_sub]
      -- Simplify each of the 4 terms!
      have t1 : CRing.mul (CRing.mul c4 (u (n + 1))) (CRing.mul c4 (v (n + 1))) =
                CRing.mul c16 (CRing.mul (u (n + 1)) (v (n + 1))) := by
        rw [CRing.mul_assoc, ← CRing.mul_assoc (u (n + 1)) c4, CRing.mul_comm (u (n + 1)) c4,
            CRing.mul_assoc c4, ← CRing.mul_assoc c4 c4, hc44]
      have t2 : CRing.mul (CRing.mul c4 (u (n + 1))) (CRing.mul p2 (v n)) =
                CRing.mul c4 (CRing.mul p2 (CRing.mul (u (n + 1)) (v n))) := by
        rw [CRing.mul_assoc, ← CRing.mul_assoc (u (n + 1)) p2, CRing.mul_comm (u (n + 1)) p2,
            CRing.mul_assoc p2]
      have t3 : CRing.mul (CRing.mul p1 (u n)) (CRing.mul c4 (v (n + 1))) =
                CRing.mul c4 (CRing.mul p1 (CRing.mul (u n) (v (n + 1)))) := by
        rw [CRing.mul_assoc p1, ← CRing.mul_assoc (u n) c4, CRing.mul_comm (u n) c4,
            CRing.mul_assoc c4, ← CRing.mul_assoc p1 c4, CRing.mul_comm p1 c4, CRing.mul_assoc c4 p1]
      have t4 : CRing.mul (CRing.mul p1 (u n)) (CRing.mul p2 (v n)) =
                CRing.mul (CRing.mul p1 p2) (CRing.mul (u n) (v n)) := by
        rw [CRing.mul_assoc, ← CRing.mul_assoc (u n) p2, CRing.mul_comm (u n) p2,
            CRing.mul_assoc p2, ← CRing.mul_assoc p1 p2]
      rw [t1, t2, t3, t4]
      simp only [CRing.sub]
      rw [CRing.neg_add, CRing.neg_neg, CRing.left_distrib, CRing.neg_add]
      -- `(a + -b) + (-c + d) = (a + d) + (-b + -c)`!
      let a := CRing.mul c16 (CRing.mul (u (n + 1)) (v (n + 1)))
      let b := CRing.mul c4 (CRing.mul p2 (CRing.mul (u (n + 1)) (v n)))
      let c := CRing.mul c4 (CRing.mul p1 (CRing.mul (u n) (v (n + 1))))
      let d := CRing.mul (CRing.mul p1 p2) (CRing.mul (u n) (v n))
      change CRing.add (CRing.add a (CRing.neg b)) (CRing.add (CRing.neg c) d) =
             CRing.add (CRing.add a d) (CRing.add (CRing.neg b) (CRing.neg c))
      rw [CRing.add_comm (CRing.neg c) d, ← CRing.add_assoc, CRing.add_assoc a,
          CRing.add_comm (CRing.neg b) d, ← CRing.add_assoc a d, CRing.add_assoc (CRing.add a d)]
    rw [hmul, CRing.sub_add_cancel]
  -- Identity (B): `Y (n + 1) + q * Z n = 4 * s * w (n + 1)`
  have hB : ∀ n, CRing.add (Y (n + 1)) (CRing.mul q (Z n)) =
                 CRing.mul c4 (CRing.mul s (w (n + 1))) := by
    intro n
    have hu : u (n + 2) = CRing.sub (CRing.mul c4 (u (n + 1))) (CRing.mul p1 (u n)) := rfl
    have hv : v (n + 2) = CRing.sub (CRing.mul c4 (v (n + 1))) (CRing.mul p2 (v n)) := rfl
    have hmul : Y (n + 1) = CRing.sub (CRing.mul c4 (CRing.mul s (w (n + 1)))) (CRing.mul q (Z n)) := by
      dsimp only [Y, Z, s, q, w]
      rw [hu, hv, CRing.sub_mul, CRing.mul_sub, CRing.mul_sub, CRing.mul_sub]
      have t1 : CRing.mul p2 (CRing.mul (CRing.mul c4 (u (n + 1))) (v (n + 1))) =
                CRing.mul c4 (CRing.mul p2 (CRing.mul (u (n + 1)) (v (n + 1)))) := by
        rw [← CRing.mul_assoc p2 (CRing.mul c4 _), ← CRing.mul_assoc p2 c4, CRing.mul_comm p2 c4,
            CRing.mul_assoc c4 p2, CRing.mul_assoc c4, CRing.mul_assoc p2]
      have t2 : CRing.mul p2 (CRing.mul (CRing.mul p1 (u n)) (v (n + 1))) =
                CRing.mul (CRing.mul p1 p2) (CRing.mul (u n) (v (n + 1))) := by
        rw [← CRing.mul_assoc p2 (CRing.mul p1 _), ← CRing.mul_assoc p2 p1, CRing.mul_comm p2 p1,
            CRing.mul_assoc (CRing.mul p1 p2)]
      have t3 : CRing.mul p1 (CRing.mul (u (n + 1)) (CRing.mul c4 (v (n + 1)))) =
                CRing.mul c4 (CRing.mul p1 (CRing.mul (u (n + 1)) (v (n + 1)))) := by
        rw [← CRing.mul_assoc (u (n + 1)) c4, CRing.mul_comm (u (n + 1)) c4,
            CRing.mul_assoc c4, ← CRing.mul_assoc p1 c4, CRing.mul_comm p1 c4, CRing.mul_assoc c4 p1]
      have t4 : CRing.mul p1 (CRing.mul (u (n + 1)) (CRing.mul p2 (v n))) =
                CRing.mul (CRing.mul p1 p2) (CRing.mul (u (n + 1)) (v n)) := by
        rw [← CRing.mul_assoc (u (n + 1)) p2, CRing.mul_comm (u (n + 1)) p2,
            CRing.mul_assoc p2, ← CRing.mul_assoc p1 p2]
      rw [t1, t2, t3, t4]
      simp only [CRing.sub]
      rw [CRing.right_distrib, CRing.left_distrib, CRing.left_distrib, CRing.neg_add]
      let a := CRing.mul c4 (CRing.mul p2 (CRing.mul (u (n + 1)) (v (n + 1))))
      let b := CRing.mul (CRing.mul p1 p2) (CRing.mul (u n) (v (n + 1)))
      let c := CRing.mul c4 (CRing.mul p1 (CRing.mul (u (n + 1)) (v (n + 1))))
      let d := CRing.mul (CRing.mul p1 p2) (CRing.mul (u (n + 1)) (v n))
      change CRing.add (CRing.add a (CRing.neg b)) (CRing.add c (CRing.neg d)) =
             CRing.add (CRing.add c a) (CRing.add (CRing.neg d) (CRing.neg b))
      rw [← CRing.add_assoc, CRing.add_assoc a, CRing.add_comm (CRing.neg b) c,
          ← CRing.add_assoc a c, CRing.add_comm a c, CRing.add_assoc (CRing.add c a),
          CRing.add_comm (CRing.neg b) (CRing.neg d)]
    rw [hmul, CRing.sub_add_cancel]
  -- Identity (C): `Z (n + 1) + Y n = 8 * w (n + 1)`
  have hC : ∀ n, CRing.add (Z (n + 1)) (Y n) = CRing.mul c8 (w (n + 1)) := by
    intro n
    have hu : u (n + 2) = CRing.sub (CRing.mul c4 (u (n + 1))) (CRing.mul p1 (u n)) := rfl
    have hv : v (n + 2) = CRing.sub (CRing.mul c4 (v (n + 1))) (CRing.mul p2 (v n)) := rfl
    have hmul : Z (n + 1) = CRing.sub (CRing.mul c8 (w (n + 1))) (Y n) := by
      dsimp only [Z, Y, w]
      rw [hu, hv, CRing.sub_mul, CRing.mul_sub]
      have t1 : CRing.mul (CRing.mul c4 (u (n + 1))) (v (n + 1)) = CRing.mul c4 (CRing.mul (u (n + 1)) (v (n + 1))) :=
        CRing.mul_assoc _ _ _
      have t2 : CRing.mul (CRing.mul p1 (u n)) (v (n + 1)) = CRing.mul p1 (CRing.mul (u n) (v (n + 1))) :=
        CRing.mul_assoc _ _ _
      have t3 : CRing.mul (u (n + 1)) (CRing.mul c4 (v (n + 1))) = CRing.mul c4 (CRing.mul (u (n + 1)) (v (n + 1))) := by
        rw [← CRing.mul_assoc, CRing.mul_comm (u (n + 1)) c4, CRing.mul_assoc]
      have t4 : CRing.mul (u (n + 1)) (CRing.mul p2 (v n)) = CRing.mul p2 (CRing.mul (u (n + 1)) (v n)) := by
        rw [← CRing.mul_assoc, CRing.mul_comm (u (n + 1)) p2, CRing.mul_assoc]
      rw [t1, t2, t3, t4]
      simp only [CRing.sub]
      rw [← hc44_add, CRing.right_distrib, CRing.neg_add]
      let a := CRing.mul c4 (CRing.mul (u (n + 1)) (v (n + 1)))
      let b := CRing.mul p1 (CRing.mul (u n) (v (n + 1)))
      let d := CRing.mul p2 (CRing.mul (u (n + 1)) (v n))
      change CRing.add (CRing.add a (CRing.neg b)) (CRing.add a (CRing.neg d)) =
             CRing.add (CRing.add a a) (CRing.add (CRing.neg d) (CRing.neg b))
      rw [← CRing.add_assoc, CRing.add_assoc a, CRing.add_comm (CRing.neg b) a,
          ← CRing.add_assoc a a, CRing.add_assoc (CRing.add a a), CRing.add_comm (CRing.neg b) (CRing.neg d)]
    rw [hmul, CRing.sub_add_cancel]
  -- Now combine `hA (k + 2)`, `hA k`, `hB (k + 1)`, `hC k`!
  -- Multiply `hB (k + 1)` by `c4`: `4 * Y (k + 2) + 4 * q * Z (k + 1) = 16 * s * w (k + 2)`
  have h1 : CRing.add (CRing.mul c4 (Y (k + 2))) (CRing.mul (CRing.mul c4 q) (Z (k + 1))) =
            CRing.mul (CRing.mul c16 s) (w (k + 2)) := by
    have hb := congrArg (CRing.mul c4) (hB (k + 1))
    rw [CRing.left_distrib, ← CRing.mul_assoc c4 q, ← CRing.mul_assoc c4 c4, hc44, ← CRing.mul_assoc c16 s] at hb
    exact hb
  -- Multiply `hC k` by `4 * q`: `4 * q * Z (k + 1) + 4 * q * Y k = 32 * q * w (k + 1)`
  have h2 : CRing.add (CRing.mul (CRing.mul c4 q) (Z (k + 1))) (CRing.mul q (CRing.mul c4 (Y k))) =
            CRing.mul (CRing.mul c32 q) (w (k + 1)) := by
    have hc := congrArg (CRing.mul (CRing.mul c4 q)) (hC k)
    rw [CRing.left_distrib] at hc
    have hl : CRing.mul (CRing.mul c4 q) (Y k) = CRing.mul q (CRing.mul c4 (Y k)) := by
      rw [CRing.mul_comm c4 q, CRing.mul_assoc]
    have hr : CRing.mul (CRing.mul c4 q) (CRing.mul c8 (w (k + 1))) = CRing.mul (CRing.mul c32 q) (w (k + 1)) := by
      rw [← CRing.mul_assoc, CRing.mul_assoc c4 q c8, CRing.mul_comm q c8, ← CRing.mul_assoc c4 c8, hc48]
    rw [hl, hr] at hc; exact hc
  -- Substitute `4 * Y (k + 2)` from `hA (k + 2)` and `4 * Y k` from `hA k` by adding `w (k + 4) + q * w (k + 2) + ...`:
  -- We prove: `LHS + 4*q*Z(k+1) + 4*Y(k+2) + q*(4*Y k) + 2*q*w(k+2) = RHS + 4*q*Z(k+1) + 4*Y(k+2) + q*(4*Y k) + 2*q*w(k+2)`
  -- Even cleaner: isolate `4 * Y (k + 2)` and `4 * Y k` directly via `sub`!
  have hY2 : CRing.mul c4 (Y (k + 2)) =
             CRing.sub (CRing.add (CRing.mul c16 (w (k + 3))) (CRing.mul q (w (k + 2)))) (w (k + 4)) := by
    have h := hA (k + 2)
    have hs1 := congrArg (fun x => CRing.sub x (w (k + 4))) h
    rw [CRing.add_comm (w (k + 4)), CRing.add_sub_cancel] at hs1
    exact hs1
  have hY0 : CRing.mul c4 (Y k) =
             CRing.sub (CRing.add (CRing.mul c16 (w (k + 1))) (CRing.mul q (w k))) (w (k + 2)) := by
    have h := hA k
    have hs1 := congrArg (fun x => CRing.sub x (w (k + 2))) h
    rw [CRing.add_comm (w (k + 2)), CRing.add_sub_cancel] at hs1
    exact hs1
  -- Eliminate `4 * q * Z (k + 1)`: from `h1` and `h2`,
  -- `(16*s*w(k+2) - 4*Y(k+2)) + q*(4*Y k) = 32*q*w(k+1)`
  -- i.e. `16*s*w(k+2) + q*(4*Y k) = 32*q*w(k+1) + 4*Y(k+2)`!
  have hElim : CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2))) (CRing.mul q (CRing.mul c4 (Y k))) =
               CRing.add (CRing.mul (CRing.mul c32 q) (w (k + 1))) (CRing.mul c4 (Y (k + 2))) := by
    have hsum : CRing.add (CRing.mul (CRing.mul c4 q) (Z (k + 1)))
                  (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2))) (CRing.mul q (CRing.mul c4 (Y k)))) =
                CRing.add (CRing.mul (CRing.mul c4 q) (Z (k + 1)))
                  (CRing.add (CRing.mul (CRing.mul c32 q) (w (k + 1))) (CRing.mul c4 (Y (k + 2)))) := by
      calc CRing.add (CRing.mul (CRing.mul c4 q) (Z (k + 1)))
             (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2))) (CRing.mul q (CRing.mul c4 (Y k))))
          = CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2)))
              (CRing.add (CRing.mul (CRing.mul c4 q) (Z (k + 1))) (CRing.mul q (CRing.mul c4 (Y k)))) := by
            rw [← CRing.add_assoc, CRing.add_comm (CRing.mul (CRing.mul c4 q) _), CRing.add_assoc]
        _ = CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2))) (CRing.mul (CRing.mul c32 q) (w (k + 1))) := by rw [h2]
        _ = CRing.add (CRing.add (CRing.mul c4 (Y (k + 2))) (CRing.mul (CRing.mul c4 q) (Z (k + 1))))
              (CRing.mul (CRing.mul c32 q) (w (k + 1))) := by rw [← h1]
        _ = CRing.add (CRing.mul (CRing.mul c4 q) (Z (k + 1)))
              (CRing.add (CRing.mul (CRing.mul c32 q) (w (k + 1))) (CRing.mul c4 (Y (k + 2)))) := by
            rw [CRing.add_comm (CRing.mul c4 (Y (k + 2))), CRing.add_assoc,
                CRing.add_comm (CRing.mul c4 (Y (k + 2)))]
    exact CRing.add_left_cancel hsum
  -- Substitute `hY2` and `hY0` into `hElim`, and cancel `16*q*w(k+1)` + move `-w(k+4)` and `-q*w(k+2)`!
  rw [hY2, hY0] at hElim
  -- Add `w (k + 4) + q * w (k + 2)` to both sides of `hElim` to remove ALL subtractions!
  have hclean : CRing.add (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2)))
                  (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul q q) (w k))))
                  (w (k + 4)) =
                CRing.add (CRing.add (CRing.mul (CRing.mul c32 q) (w (k + 1)))
                  (CRing.add (CRing.mul c16 (w (k + 3))) (CRing.mul q (w (k + 2)))))
                  (CRing.mul q (w (k + 2))) := by
    have hstep := congrArg (fun x => CRing.add (CRing.add x (w (k + 4))) (CRing.mul q (w (k + 2)))) hElim
    -- Simplify LHS of `hstep`!
    have hL : CRing.add (CRing.add (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2)))
                (CRing.mul q (CRing.sub (CRing.add (CRing.mul c16 (w (k + 1))) (CRing.mul q (w k))) (w (k + 2)))))
                (w (k + 4))) (CRing.mul q (w (k + 2))) =
              CRing.add (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2)))
                (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul q q) (w k))))
                (w (k + 4)) := by
      rw [CRing.mul_sub, CRing.left_distrib q, ← CRing.mul_assoc q c16, CRing.mul_comm q c16, ← CRing.mul_assoc q q]
      rw [CRing.add_assoc (CRing.add _ _), CRing.add_comm (w (k + 4)), ← CRing.add_assoc (CRing.add _ _),
          CRing.add_assoc (CRing.mul (CRing.mul c16 s) _), CRing.sub_add_cancel]
    have hR : CRing.add (CRing.add (CRing.add (CRing.mul (CRing.mul c32 q) (w (k + 1)))
                (CRing.sub (CRing.add (CRing.mul c16 (w (k + 3))) (CRing.mul q (w (k + 2)))) (w (k + 4))))
                (w (k + 4))) (CRing.mul q (w (k + 2))) =
              CRing.add (CRing.add (CRing.mul (CRing.mul c32 q) (w (k + 1)))
                (CRing.add (CRing.mul c16 (w (k + 3))) (CRing.mul q (w (k + 2)))))
                (CRing.mul q (w (k + 2))) := by
      rw [CRing.add_assoc (CRing.mul (CRing.mul c32 q) _), CRing.sub_add_cancel]
    rw [hL, hR] at hstep; exact hstep
  -- Finally, cancel `16 * q * w (k + 1)` and `2 * q * w (k + 2)` from `hclean`!
  have hfinal : CRing.add (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul c2 q) (w (k + 2))))
                  (CRing.add (w (k + 4))
                    (CRing.add (CRing.mul (CRing.sub (CRing.mul c16 s) (CRing.mul c2 q)) (w (k + 2)))
                               (CRing.mul (CRing.mul q q) (w k)))) =
                CRing.add (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul c2 q) (w (k + 2))))
                  (CRing.add (CRing.mul c16 (w (k + 3)))
                             (CRing.mul (CRing.mul c16 q) (w (k + 1)))) := by
    have hL : CRing.add (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul c2 q) (w (k + 2))))
                (CRing.add (w (k + 4))
                  (CRing.add (CRing.mul (CRing.sub (CRing.mul c16 s) (CRing.mul c2 q)) (w (k + 2)))
                             (CRing.mul (CRing.mul q q) (w k)))) =
              CRing.add (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2)))
                (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul q q) (w k))))
                (w (k + 4)) := by
      rw [CRing.sub_mul]
      have hcan : CRing.add (CRing.mul (CRing.mul c2 q) (w (k + 2)))
                    (CRing.sub (CRing.mul (CRing.mul c16 s) (w (k + 2))) (CRing.mul (CRing.mul c2 q) (w (k + 2)))) =
                  CRing.mul (CRing.mul c16 s) (w (k + 2)) := by
        rw [CRing.add_comm, CRing.sub_add_cancel]
      -- Reorder terms to cancel `2*q*w(k+2)`!
      calc CRing.add (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul c2 q) (w (k + 2))))
             (CRing.add (w (k + 4)) (CRing.add (CRing.sub (CRing.mul (CRing.mul c16 s) (w (k + 2)))
               (CRing.mul (CRing.mul c2 q) (w (k + 2)))) (CRing.mul (CRing.mul q q) (w k))))
          = CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1)))
              (CRing.add (CRing.mul (CRing.mul c2 q) (w (k + 2)))
                (CRing.add (CRing.sub (CRing.mul (CRing.mul c16 s) (w (k + 2)))
                  (CRing.mul (CRing.mul c2 q) (w (k + 2)))) (CRing.add (CRing.mul (CRing.mul q q) (w k)) (w (k + 4))))) := by
            rw [CRing.add_assoc (CRing.mul (CRing.mul c16 q) _)]
            congr 1; congr 1
            rw [CRing.add_comm (w (k + 4)), CRing.add_assoc]
        _ = CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1)))
              (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2)))
                (CRing.add (CRing.mul (CRing.mul q q) (w k)) (w (k + 4)))) := by
            rw [← CRing.add_assoc (CRing.mul (CRing.mul c2 q) _), hcan]
        _ = CRing.add (CRing.add (CRing.mul (CRing.mul c16 s) (w (k + 2)))
              (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul q q) (w k))))
              (w (k + 4)) := by
            rw [← CRing.add_assoc, CRing.add_comm (CRing.mul (CRing.mul c16 q) _),
                CRing.add_assoc (CRing.mul (CRing.mul c16 s) _),
                ← CRing.add_assoc (CRing.mul (CRing.mul c16 q) _),
                ← CRing.add_assoc (CRing.mul (CRing.mul c16 s) _)]
    have hR : CRing.add (CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul c2 q) (w (k + 2))))
                (CRing.add (CRing.mul c16 (w (k + 3))) (CRing.mul (CRing.mul c16 q) (w (k + 1)))) =
              CRing.add (CRing.add (CRing.mul (CRing.mul c32 q) (w (k + 1)))
                (CRing.add (CRing.mul c16 (w (k + 3))) (CRing.mul q (w (k + 2)))))
                (CRing.mul q (w (k + 2))) := by
      have h32 : CRing.mul (CRing.mul c32 q) (w (k + 1)) =
                 CRing.add (CRing.mul (CRing.mul c16 q) (w (k + 1))) (CRing.mul (CRing.mul c16 q) (w (k + 1))) := by
        rw [← hc16_add, CRing.right_distrib, CRing.right_distrib]
      have h2q : CRing.mul (CRing.mul c2 q) (w (k + 2)) =
                 CRing.add (CRing.mul q (w (k + 2))) (CRing.mul q (w (k + 2))) := by
        rw [← hq2, CRing.right_distrib]
      rw [h32, h2q]
      -- Both sides are sums of the exact same 5 terms: `a + (b + b) + (c + a) = ((a + a) + (c + b)) + b`!
      let a := CRing.mul (CRing.mul c16 q) (w (k + 1))
      let b := CRing.mul q (w (k + 2))
      let c := CRing.mul c16 (w (k + 3))
      change CRing.add (CRing.add a (CRing.add b b)) (CRing.add c a) =
             CRing.add (CRing.add (CRing.add a a) (CRing.add c b)) b
      calc CRing.add (CRing.add a (CRing.add b b)) (CRing.add c a)
          = CRing.add (CRing.add a a) (CRing.add (CRing.add c b) b) := by
            rw [CRing.add_comm c a, ← CRing.add_assoc, CRing.add_assoc a, CRing.add_comm (CRing.add b b) a,
                ← CRing.add_assoc a a, CRing.add_assoc (CRing.add a a), CRing.add_comm (CRing.add b b) c,
                ← CRing.add_assoc c b b]
        _ = CRing.add (CRing.add (CRing.add a a) (CRing.add c b)) b := (CRing.add_assoc _ _ _).symm
    rw [hL, hR]; exact hclean
  exact CRing.add_left_cancel hfinal

/-! ### Section 3: Conjecture 2 (`T 3 k = 4 ^ (k - 1) * a001353 k`) -/

/-- OEIS A001353: `a(0) = 0, a(1) = 1, a(k + 2) = 4 * a(k + 1) - a(k)`. -/
def a001353 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => 4 * a001353 (k + 1) - a001353 k

theorem a001353_mono (k : Nat) : a001353 k ≤ a001353 (k + 1) := by
  induction k with
  | zero => decide
  | succ r ih =>
    change a001353 (r + 1) ≤ 4 * a001353 (r + 1) - a001353 r
    omega

theorem a001353_eq_tridiagSeq (k : Nat) :
    (a001353 k : Int) = tridiagSeq (4 : Int) 1 k := by
  suffices h : ∀ n m, m ≤ n → (a001353 m : Int) = tridiagSeq (4 : Int) 1 m from h k k (Nat.le_refl k)
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    rw [hm0]; rfl
  | succ r ih =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m1 =>
      cases m1 with
      | zero => rfl
      | succ m2 =>
        have h1 := ih (m2 + 1) (by omega)
        have h0 := ih m2 (by omega)
        have hle := a001353_mono m2
        unfold a001353 tridiagSeq
        change ((4 * a001353 (m2 + 1) - a001353 m2 : Nat) : Int) =
               4 * tridiagSeq (4 : Int) 1 (m2 + 1) + -(1 * tridiagSeq (4 : Int) 1 m2)
        rw [← h1, ← h0]; omega

/-- **Conjecture 2 (OEIS A400778)**: `T 3 k = 4 ^ (k - 1) * a001353 k` for all `k ≥ 1`. -/
theorem T_three_eq (k : Nat) (hk : 1 ≤ k) : T 3 k = 4 ^ (k - 1) * a001353 k := by
  suffices hInt : (T 3 k : Int) = (4 : Int) ^ (k - 1) * tridiagSeq (4 : Int) 1 k by
    rw [← a001353_eq_tridiagSeq] at hInt
    have hpow : ((4 ^ (k - 1) : Nat) : Int) = (4 : Int) ^ (k - 1) := by
      induction k - 1 with
      | zero => rfl
      | succ r ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
    rw [← hpow, ← Int.natCast_mul] at hInt
    exact Int.ofNat.inj hInt
  rw [T_master 3 k (by omega) hk]
  have hev : evenIntCount 3 k = k - 1 := by unfold evenIntCount; omega
  rw [hev]
  congr 1
  -- Show `det (oddIntLaplacian 3 k) = det (tridiagMat (k - 1) 4 (fun _ => -1) (fun _ => -1)) = tridiagSeq 4 1 k`!
  have hlen : (oddIntList 3 k).length = k - 1 := by rw [oddIntList_length 3 k (by omega) hk]; omega
  have hsub : k - 1 + 1 = k := by omega
  -- Wait: `det_tridiag` gives `tridiagSeq 4 1 ((k - 1) + 1) = tridiagSeq 4 1 k`!
  -- Biject `oddIntList 3 k` with `Fin (k - 1)` via `v ↦ C - 1` (`j ↦ (if (j+1)%2 = 1 then 2 else 1, j + 1)`)!
  let fwd : Fin (oddIntList 3 k).length → Fin (k - 1) := fun i =>
    let vi := (oddIntList 3 k)[i]
    have hs := (mem_oddIntList 3 k vi).mp (List.getElem_mem i.isLt)
    ⟨gridC 3 k vi.castSucc - 1, by omega⟩
  have hfwd_inj : ∀ i1 i2, fwd i1 = fwd i2 → i1 = i2 := by
    intro i1 i2 h
    have hC_sub : (fwd i1).val = (fwd i2).val := congrArg Fin.val h
    dsimp only [fwd] at hC_sub
    have hs1 := (mem_oddIntList 3 k ((oddIntList 3 k)[i1])).mp (List.getElem_mem i1.isLt)
    have hs2 := (mem_oddIntList 3 k ((oddIntList 3 k)[i2])).mp (List.getElem_mem i2.isLt)
    have hC : gridC 3 k ((oddIntList 3 k)[i1]).castSucc = gridC 3 k ((oddIntList 3 k)[i2]).castSucc := by omega
    have hR : gridR 3 k ((oddIntList 3 k)[i1]).castSucc = gridR 3 k ((oddIntList 3 k)[i2]).castSucc := by omega
    have hv : (oddIntList 3 k)[i1] = (oddIntList 3 k)[i2] := by
      apply Fin.ext
      change ((oddIntList 3 k)[i1]).castSucc.val = ((oddIntList 3 k)[i2]).castSucc.val
      rw [← gridV_reconstruct 3 k ((oddIntList 3 k)[i1]).castSucc,
          ← gridV_reconstruct 3 k ((oddIntList 3 k)[i2]).castSucc]
      exact congrArg Fin.val (gridV_eq_of_eq 3 k hR hC)
    exact Fin.ext (list_nodup_getElem_inj (nodup_oddIntList 3 k) i1.isLt i2.isLt hv)
  let f' : Fin (k - 1) → Fin (k - 1) := fun x => fwd (Fin.cast hlen.symm x)
  have hf'_inj : ∀ x y, f' x = f' y → x = y := fun x y h => by
    have hc : Fin.cast hlen.symm x = Fin.cast hlen.symm y := hfwd_inj _ _ h
    have hv : x.val = y.val := congrArg (Fin.val : Fin (oddIntList 3 k).length → Nat) hc
    exact Fin.ext hv
  let bwd : Fin (k - 1) → Fin (oddIntList 3 k).length := fun j => Fin.cast hlen.symm (invFun f' j)
  have hinv := invFun_spec f' hf'_inj
  have hdet_eq : det (oddIntLaplacian 3 k) = det (tridiagMat (k - 1) (4 : Int) (fun _ => -1) (fun _ => -1)) := by
    apply det_eq_of_bij hlen (oddIntLaplacian 3 k) (tridiagMat (k - 1) (4 : Int) (fun _ => -1) (fun _ => -1)) fwd bwd
    · intro i; apply hfwd_inj; dsimp only [bwd]; change f' (invFun f' (fwd i)) = fwd i; exact hinv.2 (fwd i)
    · intro j; dsimp only [bwd]; change f' (invFun f' j) = j; exact hinv.2 j
    · intro i j
      unfold oddIntLaplacian tridiagMat
      have hsi := (mem_oddIntList 3 k ((oddIntList 3 k)[i])).mp (List.getElem_mem i.isLt)
      have hsj := (mem_oddIntList 3 k ((oddIntList 3 k)[j])).mp (List.getElem_mem j.isLt)
      dsimp only [fwd]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : (fwd i).val ≠ (fwd j).val := fun h => hij (hfwd_inj i j (Fin.ext h))
        dsimp only [fwd] at hne
        rw [ite_eq_right hij, ite_eq_right hne]
        by_cases hCadj : gridC 3 k ((oddIntList 3 k)[i]).castSucc + 1 = gridC 3 k ((oddIntList 3 k)[j]).castSucc ∨
                         gridC 3 k ((oddIntList 3 k)[j]).castSucc + 1 = gridC 3 k ((oddIntList 3 k)[i]).castSucc
        · have hRadj : gridR 3 k ((oddIntList 3 k)[i]).castSucc + 1 = gridR 3 k ((oddIntList 3 k)[j]).castSucc ∨
                       gridR 3 k ((oddIntList 3 k)[j]).castSucc + 1 = gridR 3 k ((oddIntList 3 k)[i]).castSucc := by omega
          rw [ite_eq_left ⟨hRadj, hCadj⟩]
          rcases hCadj with h1 | h2
          · rw [ite_eq_left (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (fun (h : _ ∧ _) => hCadj h.2), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  rw [hdet_eq, det_tridiag (R := Int) 4 1 (fun _ => -1) (fun _ => -1) (fun _ => rfl) (k - 1), hsub]

/-! ### Coordinate-Reindexing Helper for `oddIntLaplacian m k` -/

/-- Laplacian matrix defined directly from a coordinate map `coord : Fin N → Nat × Nat`. -/
def coordLaplacian {N : Nat} (coord : Fin N → Nat × Nat) : Mat Int N N :=
  fun i j =>
    if i = j then 4
    else if ((coord i).1 + 1 = (coord j).1 ∨ (coord j).1 + 1 = (coord i).1) ∧
            ((coord i).2 + 1 = (coord j).2 ∨ (coord j).2 + 1 = (coord i).2) then -1
    else 0

theorem matMul_zero_left {R : Type} [CRing R] {m k n : Nat} (A : Mat R k n) :
    matMul (matZero (R := R) m k) A = matZero m n := by
  funext i j; simp only [matMul, matZero]
  have hz : ∀ t : Fin k, CRing.mul (CRing.zero : R) (A t j) = CRing.zero := fun _ => CRing.zero_mul _
  rw [finSum_congr hz, finSum_zero]

theorem matMul_zero_right {R : Type} [CRing R] {m k n : Nat} (A : Mat R m k) :
    matMul A (matZero (R := R) k n) = matZero m n := by
  funext i j; simp only [matMul, matZero]
  have hz : ∀ t : Fin k, CRing.mul (A i t) (CRing.zero : R) = CRing.zero := fun _ => CRing.mul_zero _
  rw [finSum_congr hz, finSum_zero]

theorem det_oddIntLaplacian_eq_coord (m k N : Nat) (hN : (oddIntList m k).length = N)
    (coord : Fin N → Nat × Nat)
    (hmem : ∀ j : Fin N, 1 ≤ (coord j).1 ∧ (coord j).1 ≤ m - 1 ∧
                         1 ≤ (coord j).2 ∧ (coord j).2 ≤ k - 1 ∧
                         ((coord j).1 + (coord j).2) % 2 = 1)
    (hinj : ∀ j1 j2 : Fin N, coord j1 = coord j2 → j1 = j2) :
    det (oddIntLaplacian m k) = det (coordLaplacian coord) := by
  by_cases hN0 : N = 0
  · have hL0 : (oddIntList m k).length = 0 := by omega
    subst hN0
    exact det_eq_of_bij hL0 _ _ (fun i => Fin.elim0 (Fin.cast hL0 i)) Fin.elim0
      (fun i => Fin.elim0 (Fin.cast hL0 i)) (fun j => Fin.elim0 j)
      (fun i => Fin.elim0 (Fin.cast hL0 i))
  have h0 := hmem ⟨0, by omega⟩
  have hm : 2 ≤ m := by omega
  have hk : 2 ≤ k := by omega
  have hex : ∀ j : Fin N, ∃ idx : Fin (oddIntList m k).length,
      gridR m k ((oddIntList m k)[idx]).castSucc = (coord j).1 ∧
      gridC m k ((oddIntList m k)[idx]).castSucc = (coord j).2 := by
    intro j
    have hj := hmem j
    have hne0 : ¬((coord j).1 = 0 ∧ (coord j).2 = 0) := by omega
    have hlt : (gridV m k (coord j).1 (coord j).2 (by omega) (by omega)).val < gridN m k := by
      unfold gridV; rw [ite_eq_right hne0]; dsimp only
      have h1 : (coord j).1 * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
      have h2 : (m + 1) * (k + 1) = m * (k + 1) + (k + 1) := Nat.add_one_mul m (k + 1)
      have h3 := gridN_succ m k
      have h4 : 1 * (k + 1) ≤ (coord j).1 * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
      rw [Nat.one_mul] at h4; omega
    let v : Fin (gridN m k) := ⟨(gridV m k (coord j).1 (coord j).2 (by omega) (by omega)).val, hlt⟩
    have hv_cast : v.castSucc = gridV m k (coord j).1 (coord j).2 (by omega) (by omega) := Fin.ext rfl
    have hd := gridV_decode m k (coord j).1 (coord j).2 (by omega) (by omega)
    have hv_mem : v ∈ oddIntList m k := by
      rw [mem_oddIntList, hv_cast, hd.1, hd.2]; omega
    rcases List.getElem_of_mem hv_mem with ⟨idx, hidx, hget⟩
    refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
    · change gridR m k ((oddIntList m k)[idx]'hidx).castSucc = (coord j).1; rw [hget, hv_cast]; exact hd.1
    · change gridC m k ((oddIntList m k)[idx]'hidx).castSucc = (coord j).2; rw [hget, hv_cast]; exact hd.2
  let bwd : Fin N → Fin (oddIntList m k).length := fun j => Classical.choose (hex j)
  have hbwd_spec : ∀ j : Fin N,
      gridR m k ((oddIntList m k)[bwd j]).castSucc = (coord j).1 ∧
      gridC m k ((oddIntList m k)[bwd j]).castSucc = (coord j).2 :=
    fun j => Classical.choose_spec (hex j)
  have hbwd_inj : ∀ j1 j2 : Fin N, bwd j1 = bwd j2 → j1 = j2 := by
    intro j1 j2 h
    apply hinj
    have h1 := hbwd_spec j1
    have h2 := hbwd_spec j2
    have hget : (oddIntList m k)[bwd j1] = (oddIntList m k)[bwd j2] :=
      congrArg (fun x : Fin (oddIntList m k).length => (oddIntList m k)[x]) h
    rw [hget] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  let bwd' : Fin N → Fin N := fun j => Fin.cast hN (bwd j)
  have hbwd'_inj : ∀ j1 j2, bwd' j1 = bwd' j2 → j1 = j2 := fun j1 j2 h => by
    apply hbwd_inj
    exact Fin.ext (congrArg (Fin.val : Fin N → Nat) h)
  let fwd : Fin (oddIntList m k).length → Fin N := fun i => invFun bwd' (Fin.cast hN i)
  have hinv := invFun_spec bwd' hbwd'_inj
  apply det_eq_of_bij hN (oddIntLaplacian m k) (coordLaplacian coord) fwd bwd
  · intro i
    have h1 := hinv.2 (Fin.cast hN i)
    exact Fin.ext (congrArg (Fin.val : Fin N → Nat) h1)
  · intro j
    exact hinv.1 j
  · intro i j
    have hfi : bwd (fwd i) = i := by
      have h1 := hinv.2 (Fin.cast hN i)
      exact Fin.ext (congrArg (Fin.val : Fin N → Nat) h1)
    have hfj : bwd (fwd j) = j := by
      have h1 := hinv.2 (Fin.cast hN j)
      exact Fin.ext (congrArg (Fin.val : Fin N → Nat) h1)
    have hsi := hbwd_spec (fwd i)
    have hsj := hbwd_spec (fwd j)
    have hgi : (oddIntList m k)[bwd (fwd i)] = (oddIntList m k)[i] :=
      congrArg (fun x : Fin (oddIntList m k).length => (oddIntList m k)[x]) hfi
    have hgj : (oddIntList m k)[bwd (fwd j)] = (oddIntList m k)[j] :=
      congrArg (fun x : Fin (oddIntList m k).length => (oddIntList m k)[x]) hfj
    rw [hgi] at hsi; rw [hgj] at hsj
    unfold oddIntLaplacian coordLaplacian
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : fwd i ≠ fwd j := fun h => hij (by rw [← hfi, ← hfj, h])
      rw [ite_eq_right hij, ite_eq_right hne, hsi.1, hsi.2, hsj.1, hsj.2]

theorem int_pow_ne_zero (c : Int) (hc : c ≠ 0) (n : Nat) : c ^ n ≠ 0 := by
  induction n with
  | zero => rw [Int.pow_zero]; decide
  | succ r ih =>
    rw [Int.pow_succ]
    intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h2
    · exact ih h1
    · exact hc h2

theorem natCast_pow_eq (b n : Nat) : ((b ^ n : Nat) : Int) = (b : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ r ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]

/-! ### Section 4: Conjecture 3 (`m = 4`) -/

/-- Column-selection matrix `U4 n : Mat Int n (n / 2)` with `U4 n i s = 1` iff `i = 2s + 1`. -/
def matU4 (n : Nat) : Mat Int n (n / 2) :=
  fun i s => if i.val = 2 * s.val + 1 then 1 else 0

/-- Coordinate map for `O_int(4, k)` partitioned into `(k - 1) + (k - 1) / 2`. -/
def coord4 (k : Nat) : Fin ((k - 1) + (k - 1) / 2) → Nat × Nat :=
  fun x =>
    if x.val < k - 1 then
      (if x.val % 2 = 0 then 2 else 1, x.val + 1)
    else
      (3, 2 * (x.val - (k - 1)) + 2)

theorem det_oddInt_four (k : Nat) (hk : 1 ≤ k) :
    det (oddIntLaplacian 4 k) = tridiagSeq (4 : Int) 2 k * (4 : Int) ^ ((k - 1) / 2) := by
  let n := k - 1
  let c := n / 2
  have hn_def : n = k - 1 := rfl
  have hc_def : c = n / 2 := rfl
  have hN : (oddIntList 4 k).length = n + c := by
    rw [oddIntList_length 4 k (by omega) hk]; omega
  have hmem : ∀ j : Fin (n + c),
      1 ≤ (coord4 k j).1 ∧ (coord4 k j).1 ≤ 4 - 1 ∧
      1 ≤ (coord4 k j).2 ∧ (coord4 k j).2 ≤ k - 1 ∧
      ((coord4 k j).1 + (coord4 k j).2) % 2 = 1 := by
    intro j; unfold coord4
    by_cases hj : j.val < k - 1
    · rw [ite_eq_left hj]
      by_cases hp : j.val % 2 = 0
      · rw [ite_eq_left hp]; dsimp only; omega
      · rw [ite_eq_right hp]; dsimp only; omega
    · rw [ite_eq_right hj]; dsimp only; omega
  have hinj : ∀ j1 j2 : Fin (n + c), coord4 k j1 = coord4 k j2 → j1 = j2 := by
    intro j1 j2 h; unfold coord4 at h
    by_cases h1 : j1.val < k - 1 <;> by_cases h2 : j2.val < k - 1
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      have hC : j1.val + 1 = j2.val + 1 := congrArg Prod.snd h
      exact Fin.ext (by omega)
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      have hR := congrArg Prod.fst h
      by_cases hp : j1.val % 2 = 0
      · rw [ite_eq_left hp] at hR; omega
      · rw [ite_eq_right hp] at hR; omega
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      have hR := congrArg Prod.fst h
      by_cases hp : j2.val % 2 = 0
      · rw [ite_eq_left hp] at hR; omega
      · rw [ite_eq_right hp] at hR; omega
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      have hC : 2 * (j1.val - (k - 1)) + 2 = 2 * (j2.val - (k - 1)) + 2 := congrArg Prod.snd h
      exact Fin.ext (by omega)
  rw [det_oddIntLaplacian_eq_coord 4 k (n + c) hN (coord4 k) hmem hinj]
  -- Define block matrices `L4`, `P4`, `D4`!
  let A : Mat Int n n := tridiagMat n (4 : Int) (fun _ => -1) (fun _ => -1)
  let W : Mat Int n c := fun i s => if i.val = 2 * s.val ∨ i.val = 2 * s.val + 2 then -1 else 0
  let U : Mat Int n c := matU4 n
  let T2 : Mat Int n n := tridiagMat n (4 : Int)
    (fun j => if j % 2 = 0 then -1 else -2)
    (fun j => if j % 2 = 0 then -2 else -1)
  let L4 : Mat Int (n + c) (n + c) := blockMat A W (matTrans W) (matSmul (4 : Int) (matId c))
  let P4 : Mat Int (n + c) (n + c) := blockMat (matId n) U (matTrans U) (matNeg (matId c))
  let D4 : Mat Int (n + c) (n + c) := blockMat T2 (matZero n c) (matZero c n) (matSmul (4 : Int) (matId c))
  have hL4 : coordLaplacian (coord4 k) = L4 := by
    funext i j
    simp only [coordLaplacian, coord4, L4, blockMat, A, W, tridiagMat, matTrans, matSmul, matId]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · have hi' : i.val < k - 1 := hi
      have hj' : j.val < k - 1 := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        rw [ite_eq_right hij, ite_eq_right hne]
        by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · have hR : ((if i.val % 2 = 0 then 2 else 1) + 1 = (if j.val % 2 = 0 then 2 else 1) ∨
                     (if j.val % 2 = 0 then 2 else 1) + 1 = (if i.val % 2 = 0 then 2 else 1)) := by
            by_cases hpi : i.val % 2 = 0
            · have hpj : j.val % 2 ≠ 0 := by omega
              rw [ite_eq_left hpi, ite_eq_right hpj]; omega
            · have hpj : j.val % 2 = 0 := by omega
              rw [ite_eq_right hpi, ite_eq_left hpj]; omega
          have hC : i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1 := by omega
          rw [ite_eq_left ⟨hR, hC⟩]
          rcases hadj with h1 | h2
          · rw [ite_eq_left h1]
          · rw [ite_eq_right (by omega), ite_eq_left h2]
        · rw [ite_eq_right (fun (h : _ ∧ _) => by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · have hi' : i.val < k - 1 := hi
      have hj' : ¬ (j.val < k - 1) := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right hij]
      by_cases hW : i.val = 2 * (j.val - n) ∨ i.val = 2 * (j.val - n) + 2
      · have hpi : i.val % 2 = 0 := by omega
        have hcond : ((if i.val % 2 = 0 then 2 else 1) + 1 = 3 ∨ 3 + 1 = (if i.val % 2 = 0 then 2 else 1)) ∧
                     (i.val + 1 + 1 = 2 * (j.val - (k - 1)) + 2 ∨ 2 * (j.val - (k - 1)) + 2 + 1 = i.val + 1) := by
          rw [ite_eq_left hpi]; omega
        rw [ite_eq_left hcond, ite_eq_left hW]
      · have hnot : ¬ (((if i.val % 2 = 0 then 2 else 1) + 1 = 3 ∨ 3 + 1 = (if i.val % 2 = 0 then 2 else 1)) ∧
                       (i.val + 1 + 1 = 2 * (j.val - (k - 1)) + 2 ∨ 2 * (j.val - (k - 1)) + 2 + 1 = i.val + 1)) := by
          intro h; omega
        rw [ite_eq_right hnot, ite_eq_right hW]
    · have hi' : ¬ (i.val < k - 1) := hi
      have hj' : j.val < k - 1 := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right hij]
      by_cases hW : j.val = 2 * (i.val - n) ∨ j.val = 2 * (i.val - n) + 2
      · have hpj : j.val % 2 = 0 := by omega
        have hcond : (3 + 1 = (if j.val % 2 = 0 then 2 else 1) ∨ (if j.val % 2 = 0 then 2 else 1) + 1 = 3) ∧
                     (2 * (i.val - (k - 1)) + 2 + 1 = j.val + 1 ∨ j.val + 1 + 1 = 2 * (i.val - (k - 1)) + 2) := by
          rw [ite_eq_left hpj]; omega
        rw [ite_eq_left hcond, ite_eq_left hW]
      · have hnot : ¬ ((3 + 1 = (if j.val % 2 = 0 then 2 else 1) ∨ (if j.val % 2 = 0 then 2 else 1) + 1 = 3) ∧
                       (2 * (i.val - (k - 1)) + 2 + 1 = j.val + 1 ∨ j.val + 1 + 1 = 2 * (i.val - (k - 1)) + 2)) := by
          intro h; omega
        rw [ite_eq_right hnot, ite_eq_right hW]
    · have hi' : ¬ (i.val < k - 1) := hi
      have hj' : ¬ (j.val < k - 1) := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · have hne : (⟨i.val - n, by omega⟩ : Fin c) ≠ ⟨j.val - n, by omega⟩ := fun h => by
          apply hij; have hv := congrArg (Fin.val : Fin c → Nat) h; dsimp only at hv; exact Fin.ext (by omega)
        rw [ite_eq_right hij, ite_eq_right (by omega), ite_eq_right hne]; rfl
  -- Helper identities for `U = matU4 n`
  have hUtU : matMul (matTrans U) U = matId c := by
    funext s t
    simp only [matMul, matTrans, U, matU4, matId]
    have hlt : 2 * s.val + 1 < n := by omega
    rw [finSum_single ⟨2 * s.val + 1, hlt⟩]
    · simp only [↓reduceIte]
      by_cases hst : s = t
      · subst hst; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · have hne : 2 * s.val + 1 ≠ 2 * t.val + 1 := fun h => hst (Fin.ext (by omega))
        rw [ite_eq_right hne, ite_eq_right hst]; rfl
    · intro x hx
      have hne : x.val ≠ 2 * s.val + 1 := fun h => hx (Fin.ext h)
      rw [ite_eq_right hne]; exact Int.zero_mul _
  -- Prove `det P4 = (-2) ^ c ≠ 0`
  have hdetP4_ne : det P4 ≠ 0 := by
    let E4 : Mat Int (n + c) (n + c) := blockMat (matId n) (matZero n c) (matNeg (matTrans U)) (matId c)
    have hdetE4 : det E4 = CRing.one := by
      rw [det_blockLower, det_id, det_id]; rfl
    have hE4P4 : matMul E4 P4 = blockMat (matId n) U (matZero c n) (matSmul (-2 : Int) (matId c)) := by
      dsimp only [E4, P4]
      rw [blockMat_mul, matMul_id_left, matMul_id_left, matMul_id_right, matMul_id_left,
          matMul_id_left, matMul_zero_left, matMul_zero_left]
      funext i j
      simp only [blockMat, matAdd, matZero, matSmul, matId]
      by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
      · exact CRing.add_zero _
      · exact CRing.add_zero _
      · exact CRing.neg_add_cancel _
      · have h1 : matMul (matNeg (matTrans U)) U ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩ =
                  CRing.neg (matMul (matTrans U) U ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩) := by
          simp only [matMul, matNeg]
          rw [← finSum_neg]
          apply finSum_congr; intro t; exact CRing.neg_mul _ _
        rw [h1, hUtU]
        simp only [matNeg, matId]
        by_cases hst : (⟨i.val - n, by omega⟩ : Fin c) = ⟨j.val - n, by omega⟩
        · simp only [hst, ↓reduceIte]; rfl
        · simp only [hst, ↓reduceIte]; rfl
    have hdet : det P4 = (-2 : Int) ^ c := by
      have hm := det_mul E4 P4
      rw [hdetE4, CRing.one_mul, hE4P4, det_blockUpper, det_id, CRing.one_mul, det_smul_id, CRing.pow_int] at hm
      exact hm.symm
    rw [hdet]
    exact int_pow_ne_zero (-2) (by decide) c
  -- Prove `P4 * L4 = D4 * P4`!
  have hPL : matMul P4 L4 = matMul D4 P4 := by
    dsimp only [P4, L4, D4]
    rw [blockMat_mul, blockMat_mul, matMul_id_left, matMul_id_left, matMul_id_right,
        matMul_zero_left, matMul_zero_left, matMul_zero_left, matMul_zero_left]
    funext i j
    simp only [blockMat, matAdd, matZero]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
    · -- Block (1, 1): `A + U * W^T = T2 + 0`
      rw [CRing.add_zero]
      change A ⟨i.val, hi⟩ ⟨j.val, hj⟩ + matMul U (matTrans W) ⟨i.val, hi⟩ ⟨j.val, hj⟩ = T2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      by_cases hpi : i.val % 2 = 0
      · have hUW : matMul U (matTrans W) ⟨i.val, hi⟩ ⟨j.val, hj⟩ = 0 := by
          simp only [matMul, U, matU4]
          have hz : ∀ s : Fin c, CRing.mul (if i.val = 2 * s.val + 1 then (1 : Int) else 0) (matTrans W s ⟨j.val, hj⟩) = CRing.zero := by
            intro s; rw [ite_eq_right (by omega)]; exact Int.zero_mul _
          rw [finSum_congr hz, finSum_zero]; rfl
        rw [hUW, Int.add_zero]
        simp only [A, T2, tridiagMat]
        by_cases heq : i.val = j.val
        · rw [ite_eq_left heq, ite_eq_left heq]
        · rw [ite_eq_right heq, ite_eq_right heq]
          by_cases h1 : i.val + 1 = j.val
          · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left hpi]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : j.val + 1 = i.val
            · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (by omega)]
            · rw [ite_eq_right h2, ite_eq_right h2]
      · have hsi : i.val / 2 < c := by omega
        have hUW : matMul U (matTrans W) ⟨i.val, hi⟩ ⟨j.val, hj⟩ =
                   if j.val + 1 = i.val ∨ i.val + 1 = j.val then -1 else 0 := by
          simp only [matMul, U, matU4, matTrans, W]
          rw [finSum_single ⟨i.val / 2, hsi⟩]
          · dsimp only
            rw [ite_eq_left (by omega)]
            change 1 * (if j.val = 2 * (i.val / 2) ∨ j.val = 2 * (i.val / 2) + 2 then (-1 : Int) else 0) = _
            rw [Int.one_mul]
            by_cases hcond : j.val + 1 = i.val ∨ i.val + 1 = j.val
            · rw [ite_eq_left (by omega), ite_eq_left hcond]
            · rw [ite_eq_right (by omega), ite_eq_right hcond]
          · intro s hs
            have hne : i.val ≠ 2 * s.val + 1 := fun h => hs (Fin.ext (by dsimp only; omega))
            rw [ite_eq_right hne]; exact Int.zero_mul _
        rw [hUW]
        simp only [A, T2, tridiagMat]
        by_cases heq : i.val = j.val
        · rw [ite_eq_left heq, ite_eq_left heq, ite_eq_right (by omega)]; rfl
        · rw [ite_eq_right heq, ite_eq_right heq]
          by_cases h1 : i.val + 1 = j.val
          · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (Or.inr h1), ite_eq_right hpi]; decide
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : j.val + 1 = i.val
            · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left (Or.inl h2), ite_eq_left (by omega)]; decide
            · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (by omega)]; rfl
    · -- Block (1, 2): `W + U * 4I = T2 * U + 0`
      rw [CRing.add_zero]
      let s : Fin c := ⟨j.val - n, by omega⟩
      have hU4 : matMul U (matSmul (4 : Int) (matId c)) ⟨i.val, hi⟩ s = 4 * U ⟨i.val, hi⟩ s := by
        simp only [matMul, matSmul, matId]
        rw [finSum_single s]
        · rw [ite_eq_left rfl]; change U ⟨i.val, hi⟩ s * (4 * 1) = _; omega
        · intro t ht; rw [ite_eq_right ht]; change U ⟨i.val, hi⟩ t * (4 * 0) = 0; omega
      have hT2U : matMul T2 U ⟨i.val, hi⟩ s = T2 ⟨i.val, hi⟩ ⟨2 * s.val + 1, by omega⟩ := by
        simp only [matMul, U, matU4]
        rw [finSum_single ⟨2 * s.val + 1, by omega⟩]
        · rw [ite_eq_left rfl]; exact Int.mul_one _
        · intro t ht
          have hne : t.val ≠ 2 * s.val + 1 := fun h => ht (Fin.ext h)
          rw [ite_eq_right hne]; exact Int.mul_zero _
      change W ⟨i.val, hi⟩ s + matMul U (matSmul (4 : Int) (matId c)) ⟨i.val, hi⟩ s = matMul T2 U ⟨i.val, hi⟩ s
      rw [hU4, hT2U]
      simp only [W, U, matU4, T2, tridiagMat]
      by_cases heq : i.val = 2 * s.val + 1
      · rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_left heq]; decide
      · rw [ite_eq_right heq, ite_eq_right heq]
        by_cases h1 : i.val = 2 * s.val
        · rw [ite_eq_left (Or.inl h1), ite_eq_left (by omega), ite_eq_left (by omega)]; decide
        · by_cases h2 : i.val = 2 * s.val + 2
          · rw [ite_eq_left (Or.inr h2), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; decide
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; decide
    · -- Block (2, 1): `U^T * A + (-I) * W^T = 0 + 4I * U^T`
      rw [CRing.zero_add]
      let s : Fin c := ⟨i.val - n, by omega⟩
      have hUtA : matMul (matTrans U) A s ⟨j.val, hj⟩ = A ⟨2 * s.val + 1, by omega⟩ ⟨j.val, hj⟩ := by
        simp only [matMul, matTrans, U, matU4]
        rw [finSum_single ⟨2 * s.val + 1, by omega⟩]
        · rw [ite_eq_left rfl]; exact Int.one_mul _
        · intro t ht
          have hne : t.val ≠ 2 * s.val + 1 := fun h => ht (Fin.ext h)
          rw [ite_eq_right hne]; exact Int.zero_mul _
      have hNegW : matMul (matNeg (matId c)) (matTrans W) s ⟨j.val, hj⟩ = -(W ⟨j.val, hj⟩ s) := by
        simp only [matMul, matNeg, matId, matTrans]
        rw [finSum_single s]
        · rw [ite_eq_left rfl]; change (-1 : Int) * W ⟨j.val, hj⟩ s = _; omega
        · intro t ht; rw [ite_eq_right (Ne.symm ht)]; change (-(0 : Int)) * W ⟨j.val, hj⟩ t = 0; omega
      have h4Ut : matMul (matSmul (4 : Int) (matId c)) (matTrans U) s ⟨j.val, hj⟩ = 4 * U ⟨j.val, hj⟩ s := by
        simp only [matMul, matSmul, matId, matTrans]
        rw [finSum_single s]
        · rw [ite_eq_left rfl]; change (4 * 1 : Int) * U ⟨j.val, hj⟩ s = _; omega
        · intro t ht; rw [ite_eq_right (Ne.symm ht)]; change (4 * 0 : Int) * U ⟨j.val, hj⟩ t = 0; omega
      change matMul (matTrans U) A s ⟨j.val, hj⟩ + matMul (matNeg (matId c)) (matTrans W) s ⟨j.val, hj⟩ =
             matMul (matSmul (4 : Int) (matId c)) (matTrans U) s ⟨j.val, hj⟩
      rw [hUtA, hNegW, h4Ut]
      simp only [A, W, U, matU4, tridiagMat]
      by_cases heq : 2 * s.val + 1 = j.val
      · have heq' : j.val = 2 * s.val + 1 := heq.symm
        have hnotW : ¬ (j.val = 2 * s.val ∨ j.val = 2 * s.val + 2) := by omega
        rw [ite_eq_left heq, ite_eq_right hnotW, ite_eq_left heq']; decide
      · have heq' : ¬ (j.val = 2 * s.val + 1) := fun h => heq h.symm
        rw [ite_eq_right heq, ite_eq_right heq']
        by_cases h1 : j.val = 2 * s.val + 2
        · have ha : 2 * s.val + 1 + 1 = j.val := by omega
          have hW1 : j.val = 2 * s.val ∨ j.val = 2 * s.val + 2 := Or.inr h1
          rw [ite_eq_left ha, ite_eq_left hW1]; decide
        · by_cases h2 : j.val = 2 * s.val
          · have ha : ¬ (2 * s.val + 1 + 1 = j.val) := by omega
            have hb : j.val + 1 = 2 * s.val + 1 := by omega
            have hW2 : j.val = 2 * s.val ∨ j.val = 2 * s.val + 2 := Or.inl h2
            rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left hW2]; decide
          · have ha : ¬ (2 * s.val + 1 + 1 = j.val) := by omega
            have hb : ¬ (j.val + 1 = 2 * s.val + 1) := by omega
            have hW0 : ¬ (j.val = 2 * s.val ∨ j.val = 2 * s.val + 2) := by omega
            rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hW0]; rfl
    · -- Block (2, 2): `U^T * W + (-I) * 4I = 0 + 4I * (-I)`
      rw [CRing.zero_add]
      let s : Fin c := ⟨i.val - n, by omega⟩
      let t : Fin c := ⟨j.val - n, by omega⟩
      have hUtW : matMul (matTrans U) W s t = 0 := by
        simp only [matMul, matTrans, U, matU4, W]
        have hs_lt : 2 * s.val + 1 < n := by have := s.isLt; omega
        rw [finSum_single ⟨2 * s.val + 1, hs_lt⟩]
        · dsimp only; rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact Int.mul_zero _
        · intro x hx
          have hne : x.val ≠ 2 * s.val + 1 := fun h => hx (Fin.ext h)
          rw [ite_eq_right hne]; exact Int.zero_mul _
      have hL : matMul (matNeg (matId c)) (matSmul (4 : Int) (matId c)) s t =
                if s = t then -4 else 0 := by
        simp only [matMul, matNeg, matSmul, matId]
        rw [finSum_single s]
        · rw [ite_eq_left rfl]
          by_cases hst : s = t
          · rw [ite_eq_left hst, ite_eq_left hst]; decide
          · rw [ite_eq_right hst, ite_eq_right hst]; decide
        · intro x hx; rw [ite_eq_right (Ne.symm hx)]; change (-(0 : Int)) * _ = 0; omega
      have hR : matMul (matSmul (4 : Int) (matId c)) (matNeg (matId c)) s t =
                if s = t then -4 else 0 := by
        simp only [matMul, matNeg, matSmul, matId]
        rw [finSum_single s]
        · rw [ite_eq_left rfl]
          by_cases hst : s = t
          · rw [ite_eq_left hst, ite_eq_left hst]; decide
          · rw [ite_eq_right hst, ite_eq_right hst]; decide
        · intro x hx; rw [ite_eq_right (Ne.symm hx)]; change (4 * 0 : Int) * _ = 0; omega
      change matMul (matTrans U) W s t + matMul (matNeg (matId c)) (matSmul (4 : Int) (matId c)) s t =
             matMul (matSmul (4 : Int) (matId c)) (matNeg (matId c)) s t
      rw [hUtW, hL, hR]; exact Int.zero_add _
  -- Take determinants and cancel `det P4 ≠ 0`!
  rw [hL4]
  have hdet_eq : det P4 * det L4 = det D4 * det P4 := by
    have h := congrArg det hPL
    rw [det_mul, det_mul] at h; exact h
  rw [Int.mul_comm (det D4) (det P4)] at hdet_eq
  have hdetL : det L4 = det D4 := Int.eq_of_mul_eq_mul_left hdetP4_ne hdet_eq
  rw [hdetL]
  dsimp only [D4]
  rw [det_blockUpper, det_smul_id, CRing.pow_int]
  have hprod : ∀ i : Nat, CRing.mul (if i % 2 = 0 then (-1 : Int) else -2)
                                    (if i % 2 = 0 then (-2 : Int) else -1) = 2 := by
    intro i; by_cases hp : i % 2 = 0
    · rw [ite_eq_left hp, ite_eq_left hp]; decide
    · rw [ite_eq_right hp, ite_eq_right hp]; decide
  have hT2 : det T2 = tridiagSeq (4 : Int) 2 k := by
    have hsub : n + 1 = k := by omega
    rw [det_tridiag (R := Int) 4 2 _ _ hprod n, hsub]
  rw [hT2]; rfl

/-- Closed form for row `m = 4`: `T 4 k = 16 ^ (k - 1) * tridiagSeq 4 2 k`. -/
theorem T_four_closed (k : Nat) (hk : 1 ≤ k) :
    (T 4 k : Int) = (16 : Int) ^ (k - 1) * tridiagSeq (4 : Int) 2 k := by
  rw [T_master 4 k (by omega) hk, det_oddInt_four k hk]
  have hexp : evenIntCount 4 k + (k - 1) / 2 = 2 * (k - 1) := by unfold evenIntCount; omega
  have hpow : (4 : Int) ^ (evenIntCount 4 k) * (4 : Int) ^ ((k - 1) / 2) = (16 : Int) ^ (k - 1) := by
    rw [← Int.pow_add, hexp]
    have h16 : ∀ r : Nat, (4 : Int) ^ (2 * r) = (16 : Int) ^ r := by
      intro r; induction r with
      | zero => rfl
      | succ s ih =>
        have h2 : 2 * (s + 1) = 2 * s + 1 + 1 := by omega
        rw [h2, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]; rfl
    exact h16 (k - 1)
  rw [Int.mul_comm (tridiagSeq (4 : Int) 2 k), ← Int.mul_assoc, hpow]

/-- **Conjecture 3 (OEIS A400778)**:
    `T(4, k) = 64 * T(4, k - 1) - 512 * T(4, k - 2)` for all `k ≥ 3` (hence for all `k ≥ 4`). -/
theorem T_four_rec (k : Nat) (hk : 3 ≤ k) :
    (T 4 k : Int) = 64 * (T 4 (k - 1) : Int) - 512 * (T 4 (k - 2) : Int) := by
  rw [T_four_closed k (by omega), T_four_closed (k - 1) (by omega), T_four_closed (k - 2) (by omega)]
  have hrec : tridiagSeq (4 : Int) 2 k = 4 * tridiagSeq (4 : Int) 2 (k - 1) - 2 * tridiagSeq (4 : Int) 2 (k - 2) := by
    have hk2 : k = (k - 2) + 2 := by omega
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    have h0 : tridiagSeq (4 : Int) 2 ((k - 2) + 2) =
              4 * tridiagSeq (4 : Int) 2 ((k - 2) + 1) - 2 * tridiagSeq (4 : Int) 2 (k - 2) := rfl
    rw [← hk2, ← hk1] at h0; exact h0
  have hp1 : (16 : Int) ^ (k - 1) = 16 * (16 : Int) ^ (k - 2) := by
    have h : k - 1 = (k - 2) + 1 := by omega
    rw [h, Int.pow_succ, Int.mul_comm]
  have hp2 : (16 : Int) ^ (k - 2) = 16 * (16 : Int) ^ (k - 3) := by
    have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Int.pow_succ, Int.mul_comm]
  have hkm1 : k - 1 - 1 = k - 2 := by omega
  have hkm2 : k - 2 - 1 = k - 3 := by omega
  rw [hkm1, hkm2, hrec, Int.mul_sub]
  have hA : (16 : Int) ^ (k - 1) * (4 * tridiagSeq (4 : Int) 2 (k - 1)) =
            64 * ((16 : Int) ^ (k - 2) * tridiagSeq (4 : Int) 2 (k - 1)) := by
    rw [hp1]
    calc 16 * (16 : Int) ^ (k - 2) * (4 * tridiagSeq (4 : Int) 2 (k - 1))
        = (16 * 4) * ((16 : Int) ^ (k - 2) * tridiagSeq (4 : Int) 2 (k - 1)) := by
          rw [Int.mul_assoc, Int.mul_left_comm ((16 : Int) ^ (k - 2)) 4, ← Int.mul_assoc]
      _ = 64 * ((16 : Int) ^ (k - 2) * tridiagSeq (4 : Int) 2 (k - 1)) := rfl
  have hB : (16 : Int) ^ (k - 1) * (2 * tridiagSeq (4 : Int) 2 (k - 2)) =
            512 * ((16 : Int) ^ (k - 3) * tridiagSeq (4 : Int) 2 (k - 2)) := by
    rw [hp1, hp2]
    calc 16 * (16 * (16 : Int) ^ (k - 3)) * (2 * tridiagSeq (4 : Int) 2 (k - 2))
        = (16 * 16 * 2) * ((16 : Int) ^ (k - 3) * tridiagSeq (4 : Int) 2 (k - 2)) := by
          rw [← Int.mul_assoc 16 16, Int.mul_assoc (16 * 16), Int.mul_left_comm ((16 : Int) ^ (k - 3)) 2,
              ← Int.mul_assoc]
      _ = 512 * ((16 : Int) ^ (k - 3) * tridiagSeq (4 : Int) 2 (k - 2)) := rfl
  rw [hA, hB]

/-! ### Section 5: Conjecture 4 (`m = 5`, via `R5 = ℤ[α]/(α² - 3α + 1)`) -/

/-- Coordinate map for `O_int(5, k)` partitioned into `(k - 1) + (k - 1)`. -/
def coord5 (k : Nat) : Fin ((k - 1) + (k - 1)) → Nat × Nat :=
  fun x =>
    if x.val < k - 1 then
      (if x.val % 2 = 0 then 2 else 1, x.val + 1)
    else
      (if (x.val - (k - 1)) % 2 = 0 then 4 else 3, (x.val - (k - 1)) + 1)

theorem det_oddInt_five_R5 (k : Nat) (hk : 1 ≤ k) :
    R5.ofInt (det (oddIntLaplacian 5 k)) =
    CRing.mul (tridiagSeq (R5.ofInt 4) R5.alpha k) (tridiagSeq (R5.ofInt 4) ⟨3, -1⟩ k) := by
  let n := k - 1
  have hn_def : n = k - 1 := rfl
  have hN : (oddIntList 5 k).length = n + n := by
    rw [oddIntList_length 5 k (by omega) hk]; omega
  have hmem : ∀ j : Fin (n + n),
      1 ≤ (coord5 k j).1 ∧ (coord5 k j).1 ≤ 5 - 1 ∧
      1 ≤ (coord5 k j).2 ∧ (coord5 k j).2 ≤ k - 1 ∧
      ((coord5 k j).1 + (coord5 k j).2) % 2 = 1 := by
    intro j; unfold coord5
    by_cases hj : j.val < k - 1
    · rw [ite_eq_left hj]
      by_cases hp : j.val % 2 = 0
      · rw [ite_eq_left hp]; dsimp only; omega
      · rw [ite_eq_right hp]; dsimp only; omega
    · rw [ite_eq_right hj]
      by_cases hp : (j.val - (k - 1)) % 2 = 0
      · rw [ite_eq_left hp]; dsimp only; omega
      · rw [ite_eq_right hp]; dsimp only; omega
  have hinj : ∀ j1 j2 : Fin (n + n), coord5 k j1 = coord5 k j2 → j1 = j2 := by
    intro j1 j2 h; unfold coord5 at h
    by_cases h1 : j1.val < k - 1 <;> by_cases h2 : j2.val < k - 1
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      have hC : j1.val + 1 = j2.val + 1 := congrArg Prod.snd h
      exact Fin.ext (by omega)
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      have hR := congrArg Prod.fst h
      by_cases hp1 : j1.val % 2 = 0 <;> by_cases hp2 : (j2.val - (k - 1)) % 2 = 0 <;>
        simp only [hp1, hp2, ↓reduceIte] at hR <;> omega
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      have hR := congrArg Prod.fst h
      by_cases hp1 : (j1.val - (k - 1)) % 2 = 0 <;> by_cases hp2 : j2.val % 2 = 0 <;>
        simp only [hp1, hp2, ↓reduceIte] at hR <;> omega
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      have hC : (j1.val - (k - 1)) + 1 = (j2.val - (k - 1)) + 1 := congrArg Prod.snd h
      exact Fin.ext (by omega)
  rw [det_oddIntLaplacian_eq_coord 5 k (n + n) hN (coord5 k) hmem hinj]
  -- Block decomposition of `L5` over `Int`, then map to `R5` via `intToR5`.
  let A : Mat Int n n := tridiagMat n (4 : Int) (fun _ => -1) (fun _ => -1)
  let B : Mat Int n n := fun i j => if i.val % 2 = 0 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0
  let C : Mat Int n n := fun i j => if i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0
  let L5 : Mat Int (n + n) (n + n) := blockMat A B C A
  have hL5 : coordLaplacian (coord5 k) = L5 := by
    funext i j
    simp only [coordLaplacian, coord5, L5, blockMat, A, B, C, tridiagMat]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · have hi' : i.val < k - 1 := hi; have hj' : j.val < k - 1 := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        rw [ite_eq_right hij, ite_eq_right hne]
        by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · have hR : (if i.val % 2 = 0 then 2 else 1) + 1 = (if j.val % 2 = 0 then 2 else 1) ∨
                    (if j.val % 2 = 0 then 2 else 1) + 1 = (if i.val % 2 = 0 then 2 else 1) := by
            by_cases hpi : i.val % 2 = 0
            · have hpj : j.val % 2 ≠ 0 := by omega
              rw [ite_eq_left hpi, ite_eq_right hpj]; omega
            · have hpj : j.val % 2 = 0 := by omega
              rw [ite_eq_right hpi, ite_eq_left hpj]; omega
          have hC : i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1 := by omega
          rw [ite_eq_left ⟨hR, hC⟩]
          rcases hadj with h1 | h2
          · rw [ite_eq_left h1]
          · rw [ite_eq_right (by omega), ite_eq_left h2]
        · rw [ite_eq_right (fun (h : _ ∧ _) => by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · have hi' : i.val < k - 1 := hi; have hj' : ¬ (j.val < k - 1) := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right hij]
      by_cases hcond : i.val % 2 = 0 ∧ (i.val + 1 = j.val - n ∨ j.val - n + 1 = i.val)
      · have hpi : i.val % 2 = 0 := hcond.1
        have hpj : ¬ ((j.val - (k - 1)) % 2 = 0) := by omega
        have hRC : ((if i.val % 2 = 0 then 2 else 1) + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                    (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if i.val % 2 = 0 then 2 else 1)) ∧
                   (i.val + 1 + 1 = j.val - (k - 1) + 1 ∨ j.val - (k - 1) + 1 + 1 = i.val + 1) := by
          rw [ite_eq_left hpi, ite_eq_right hpj]; omega
        rw [ite_eq_left hRC, ite_eq_left hcond]
      · have hnot : ¬ (((if i.val % 2 = 0 then 2 else 1) + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                        (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if i.val % 2 = 0 then 2 else 1)) ∧
                       (i.val + 1 + 1 = j.val - (k - 1) + 1 ∨ j.val - (k - 1) + 1 + 1 = i.val + 1)) := by
          intro h
          by_cases hpi : i.val % 2 = 0 <;> by_cases hpj : (j.val - (k - 1)) % 2 = 0 <;>
            simp only [hpi, hpj, ↓reduceIte] at h <;> omega
        rw [ite_eq_right hnot, ite_eq_right hcond]
    · have hi' : ¬ (i.val < k - 1) := hi; have hj' : j.val < k - 1 := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right hij]
      by_cases hcond : (i.val - n) % 2 = 1 ∧ (i.val - n + 1 = j.val ∨ j.val + 1 = i.val - n)
      · have hpi : ¬ ((i.val - (k - 1)) % 2 = 0) := by omega
        have hpj : j.val % 2 = 0 := by omega
        have hRC : ((if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if j.val % 2 = 0 then 2 else 1) ∨
                    (if j.val % 2 = 0 then 2 else 1) + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3)) ∧
                   (i.val - (k - 1) + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val - (k - 1) + 1) := by
          rw [ite_eq_right hpi, ite_eq_left hpj]; omega
        rw [ite_eq_left hRC, ite_eq_left hcond]
      · have hnot : ¬ (((if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if j.val % 2 = 0 then 2 else 1) ∨
                        (if j.val % 2 = 0 then 2 else 1) + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3)) ∧
                       (i.val - (k - 1) + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val - (k - 1) + 1)) := by
          intro h
          by_cases hpi : (i.val - (k - 1)) % 2 = 0 <;> by_cases hpj : j.val % 2 = 0 <;>
            simp only [hpi, hpj, ↓reduceIte] at h <;> omega
        rw [ite_eq_right hnot, ite_eq_right hcond]
    · have hi' : ¬ (i.val < k - 1) := hi; have hj' : ¬ (j.val < k - 1) := hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : i.val - n ≠ j.val - n := fun hv => hij (Fin.ext (by omega))
        rw [ite_eq_right hij, ite_eq_right hne]
        by_cases hadj : i.val - n + 1 = j.val - n ∨ j.val - n + 1 = i.val - n
        · have hR : (if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                    (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3) := by
            by_cases hpi : (i.val - (k - 1)) % 2 = 0
            · have hpj : (j.val - (k - 1)) % 2 ≠ 0 := by omega
              rw [ite_eq_left hpi, ite_eq_right hpj]; omega
            · have hpj : (j.val - (k - 1)) % 2 = 0 := by omega
              rw [ite_eq_right hpi, ite_eq_left hpj]; omega
          have hC : i.val - (k - 1) + 1 + 1 = j.val - (k - 1) + 1 ∨ j.val - (k - 1) + 1 + 1 = i.val - (k - 1) + 1 := by omega
          rw [ite_eq_left ⟨hR, hC⟩]
          rcases hadj with h1 | h2
          · rw [ite_eq_left h1]
          · rw [ite_eq_right (by omega), ite_eq_left h2]
        · rw [ite_eq_right (fun (h : _ ∧ _) => by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  rw [hL5]
  -- Move determinant into `R5` via `det_map intToR5`!
  have hmap : R5.ofInt (det L5) = det (matMap intToR5 L5) := det_map intToR5 L5
  rw [hmap]
  let α : R5 := R5.alpha
  let β : R5 := ⟨3, -1⟩
  let a0 : R5 := ⟨-1, 1⟩
  let a0_inv : R5 := ⟨-2, 1⟩
  let c0 : R5 := ⟨2, -1⟩
  let a : Fin n → R5 := fun _ => a0
  let b : Fin n → R5 := fun j => if j.val % 2 = 0 then ⟨1, 0⟩ else α
  let c : Fin n → R5 := fun _ => c0
  let d : Fin n → R5 := fun j => if j.val % 2 = 0 then ⟨1, 0⟩ else β
  let P5 : Mat R5 (n + n) (n + n) := blockMat (matDiag a) (matDiag b) (matDiag c) (matDiag d)
  let Tα : Mat R5 n n := tridiagMat n (R5.ofInt 4)
    (fun j => if j % 2 = 0 then R5.ofInt (-1) else CRing.neg α)
    (fun j => if j % 2 = 0 then CRing.neg α else R5.ofInt (-1))
  let Tβ : Mat R5 n n := tridiagMat n (R5.ofInt 4)
    (fun j => if j % 2 = 0 then R5.ofInt (-1) else CRing.neg β)
    (fun j => if j % 2 = 0 then CRing.neg β else R5.ofInt (-1))
  let D5 : Mat R5 (n + n) (n + n) := blockMat Tα (matZero n n) (matZero n n) Tβ
  let L5R : Mat R5 (n + n) (n + n) :=
    blockMat (matMap intToR5 A) (matMap intToR5 B) (matMap intToR5 C) (matMap intToR5 A)
  have hL5R : matMap intToR5 L5 = L5R := by
    funext i j; simp only [matMap, L5, L5R, blockMat]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
  -- Compute `det P5 = (-δ) ^ n`!
  have hdetP5 : det P5 = CRing.pow (CRing.neg R5.delta) n := by
    let fac : R5 := CRing.neg (CRing.mul c0 a0_inv)
    let E5 : Mat R5 (n + n) (n + n) := blockMat (matId n) (matZero n n) (matDiag (fun _ => fac)) (matId n)
    have hdetE5 : det E5 = CRing.one := by rw [det_blockLower, det_id]; rfl
    let s : Fin n → R5 := fun j => CRing.add (CRing.mul fac (b j)) (d j)
    have hE5P5 : matMul E5 P5 = blockMat (matDiag a) (matDiag b) (matZero n n) (matDiag s) := by
      dsimp only [E5, P5]
      rw [blockMat_mul, matMul_id_left, matMul_id_left, matMul_id_left, matMul_id_left,
          matMul_zero_left, matMul_zero_left]
      funext i j
      simp only [blockMat, matAdd, matZero]
      by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
      · exact CRing.add_zero _
      · exact CRing.add_zero _
      · rw [matDiag_mul]; simp only [matDiag, a, c]
        by_cases heq : (⟨i.val - n, by omega⟩ : Fin n) = ⟨j.val, hj⟩
        · simp only [heq, ↓reduceIte]; rfl
        · simp only [heq, ↓reduceIte]; rfl
      · rw [matDiag_mul]; simp only [matDiag, s]
        by_cases heq : (⟨i.val - n, by omega⟩ : Fin n) = ⟨j.val - n, by omega⟩
        · simp only [heq, ↓reduceIte]
        · simp only [heq, ↓reduceIte]; exact CRing.add_zero _
    have hm := det_mul E5 P5
    rw [hdetE5, CRing.one_mul, hE5P5, det_blockUpper, det_diag, det_diag, ← finProd_mul] at hm
    have hterm : ∀ j : Fin n, CRing.mul (a j) (s j) = CRing.neg R5.delta := by
      intro j; dsimp only [a, s, b, d]
      by_cases hp : j.val % 2 = 0
      · rw [ite_eq_left hp, ite_eq_left hp]; rfl
      · rw [ite_eq_right hp, ite_eq_right hp]; rfl
    rw [finProd_congr hterm, finProd_const] at hm
    exact hm.symm
  -- Prove `P5 * L5R = D5 * P5`!
  have hPL : matMul P5 L5R = matMul D5 P5 := by
    dsimp only [P5, L5R, D5]
    rw [blockMat_mul, blockMat_mul, matMul_zero_left, matMul_zero_left, matMul_zero_left, matMul_zero_left]
    funext i j
    simp only [blockMat, matAdd, matZero]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
    · -- Block (1, 1): `diag(a) * A + diag(b) * C = Tα * diag(a)`
      rw [CRing.add_zero, matDiag_mul, matDiag_mul, matMul_diag]
      simp only [matMap, intToR5, A, C, Tα, tridiagMat, a, b]
      by_cases heq : i.val = j.val
      · have hnot : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
        rw [ite_eq_left heq, ite_eq_right hnot, ite_eq_left heq]
        by_cases hp : i.val % 2 = 0
        · rw [ite_eq_left hp]; rfl
        · rw [ite_eq_right hp]; rfl
      · rw [ite_eq_right heq, ite_eq_right heq]
        by_cases h1 : i.val + 1 = j.val
        · rw [ite_eq_left h1, ite_eq_left h1]
          by_cases hp : i.val % 2 = 0
          · have hnot : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
            rw [ite_eq_left hp, ite_eq_right hnot, ite_eq_left hp]; rfl
          · have hyes : i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := ⟨by omega, Or.inl h1⟩
            rw [ite_eq_right hp, ite_eq_left hyes, ite_eq_right hp]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : j.val + 1 = i.val
          · rw [ite_eq_left h2, ite_eq_left h2]
            by_cases hp : i.val % 2 = 0
            · have hpj : ¬ (j.val % 2 = 0) := by omega
              have hnot : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
              rw [ite_eq_left hp, ite_eq_right hnot, ite_eq_right hpj]; rfl
            · have hpj : j.val % 2 = 0 := by omega
              have hyes : i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := ⟨by omega, Or.inr h2⟩
              rw [ite_eq_right hp, ite_eq_left hyes, ite_eq_left hpj]; rfl
          · have hnot : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
            rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hnot]
            by_cases hp : i.val % 2 = 0
            · rw [ite_eq_left hp]; rfl
            · rw [ite_eq_right hp]; rfl
    · -- Block (1, 2): `diag(a) * B + diag(b) * A = Tα * diag(b)`
      rw [CRing.add_zero, matDiag_mul, matDiag_mul, matMul_diag]
      simp only [matMap, intToR5, A, B, Tα, tridiagMat, a, b]
      let jj : Fin n := ⟨j.val - n, by omega⟩
      change CRing.add (CRing.mul a0 (R5.ofInt (if i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val) then -1 else 0)))
               (CRing.mul (if i.val % 2 = 0 then ⟨1, 0⟩ else α) (R5.ofInt (if i.val = jj.val then 4 else if i.val + 1 = jj.val then -1 else if jj.val + 1 = i.val then -1 else 0))) =
             CRing.mul (if i.val = jj.val then R5.ofInt 4 else if i.val + 1 = jj.val then (if i.val % 2 = 0 then R5.ofInt (-1) else CRing.neg α) else if jj.val + 1 = i.val then (if jj.val % 2 = 0 then CRing.neg α else R5.ofInt (-1)) else CRing.zero)
               (if jj.val % 2 = 0 then ⟨1, 0⟩ else α)
      by_cases heq : i.val = jj.val
      · have hnot : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
        rw [ite_eq_right hnot, ite_eq_left heq, ite_eq_left heq]
        by_cases hp : i.val % 2 = 0
        · have hpj : jj.val % 2 = 0 := by omega
          rw [ite_eq_left hp, ite_eq_left hpj]; rfl
        · have hpj : ¬ (jj.val % 2 = 0) := by omega
          rw [ite_eq_right hp, ite_eq_right hpj]; rfl
      · rw [ite_eq_right heq, ite_eq_right heq]
        by_cases h1 : i.val + 1 = jj.val
        · rw [ite_eq_left h1, ite_eq_left h1]
          by_cases hp : i.val % 2 = 0
          · have hpj : ¬ (jj.val % 2 = 0) := by omega
            have hyes : i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val) := ⟨hp, Or.inl h1⟩
            rw [ite_eq_left hyes, ite_eq_left hp, ite_eq_left hp, ite_eq_right hpj]; rfl
          · have hpj : jj.val % 2 = 0 := by omega
            have hnot : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
            rw [ite_eq_right hnot, ite_eq_right hp, ite_eq_right hp, ite_eq_left hpj]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : jj.val + 1 = i.val
          · rw [ite_eq_left h2, ite_eq_left h2]
            by_cases hp : i.val % 2 = 0
            · have hpj : ¬ (jj.val % 2 = 0) := by omega
              have hyes : i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val) := ⟨hp, Or.inr h2⟩
              rw [ite_eq_left hyes, ite_eq_left hp, ite_eq_right hpj, ite_eq_right hpj]; rfl
            · have hpj : jj.val % 2 = 0 := by omega
              have hnot : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
              rw [ite_eq_right hnot, ite_eq_right hp, ite_eq_left hpj, ite_eq_left hpj]; rfl
          · have hnot : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
            rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hnot]
            by_cases hp : i.val % 2 = 0 <;> by_cases hpj : jj.val % 2 = 0 <;>
              simp only [hp, hpj, ↓reduceIte] <;> rfl
    · -- Block (2, 1): `diag(c) * A + diag(d) * C = Tβ * diag(c)`
      rw [CRing.zero_add, matDiag_mul, matDiag_mul, matMul_diag]
      simp only [matMap, intToR5, A, C, Tβ, tridiagMat, c, d]
      let ii : Fin n := ⟨i.val - n, by omega⟩
      change CRing.add (CRing.mul c0 (R5.ofInt (if ii.val = j.val then 4 else if ii.val + 1 = j.val then -1 else if j.val + 1 = ii.val then -1 else 0)))
               (CRing.mul (if ii.val % 2 = 0 then ⟨1, 0⟩ else β) (R5.ofInt (if ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val) then -1 else 0))) =
             CRing.mul (if ii.val = j.val then R5.ofInt 4 else if ii.val + 1 = j.val then (if ii.val % 2 = 0 then R5.ofInt (-1) else CRing.neg β) else if j.val + 1 = ii.val then (if j.val % 2 = 0 then CRing.neg β else R5.ofInt (-1)) else CRing.zero)
               c0
      by_cases heq : ii.val = j.val
      · have hnot : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val)) := by omega
        rw [ite_eq_left heq, ite_eq_right hnot, ite_eq_left heq]
        by_cases hp : ii.val % 2 = 0
        · rw [ite_eq_left hp]; rfl
        · rw [ite_eq_right hp]; rfl
      · rw [ite_eq_right heq, ite_eq_right heq]
        by_cases h1 : ii.val + 1 = j.val
        · rw [ite_eq_left h1, ite_eq_left h1]
          by_cases hp : ii.val % 2 = 0
          · have hnot : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val)) := by omega
            rw [ite_eq_left hp, ite_eq_right hnot, ite_eq_left hp]; rfl
          · have hyes : ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val) := ⟨by omega, Or.inl h1⟩
            rw [ite_eq_right hp, ite_eq_left hyes, ite_eq_right hp]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : j.val + 1 = ii.val
          · rw [ite_eq_left h2, ite_eq_left h2]
            by_cases hp : ii.val % 2 = 0
            · have hpj : ¬ (j.val % 2 = 0) := by omega
              have hnot : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val)) := by omega
              rw [ite_eq_left hp, ite_eq_right hnot, ite_eq_right hpj]; rfl
            · have hpj : j.val % 2 = 0 := by omega
              have hyes : ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val) := ⟨by omega, Or.inr h2⟩
              rw [ite_eq_right hp, ite_eq_left hyes, ite_eq_left hpj]; rfl
          · have hnot : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val)) := by omega
            rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hnot]
            by_cases hp : ii.val % 2 = 0
            · rw [ite_eq_left hp]; rfl
            · rw [ite_eq_right hp]; rfl
    · -- Block (2, 2): `diag(c) * B + diag(d) * A = Tβ * diag(d)`
      rw [CRing.zero_add, matDiag_mul, matDiag_mul, matMul_diag]
      simp only [matMap, intToR5, A, B, Tβ, tridiagMat, c, d]
      let ii : Fin n := ⟨i.val - n, by omega⟩
      let jj : Fin n := ⟨j.val - n, by omega⟩
      change CRing.add (CRing.mul c0 (R5.ofInt (if ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val) then -1 else 0)))
               (CRing.mul (if ii.val % 2 = 0 then ⟨1, 0⟩ else β) (R5.ofInt (if ii.val = jj.val then 4 else if ii.val + 1 = jj.val then -1 else if jj.val + 1 = ii.val then -1 else 0))) =
             CRing.mul (if ii.val = jj.val then R5.ofInt 4 else if ii.val + 1 = jj.val then (if ii.val % 2 = 0 then R5.ofInt (-1) else CRing.neg β) else if jj.val + 1 = ii.val then (if jj.val % 2 = 0 then CRing.neg β else R5.ofInt (-1)) else CRing.zero)
               (if jj.val % 2 = 0 then ⟨1, 0⟩ else β)
      by_cases heq : ii.val = jj.val
      · have hnot : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
        rw [ite_eq_right hnot, ite_eq_left heq, ite_eq_left heq]
        by_cases hp : ii.val % 2 = 0
        · have hpj : jj.val % 2 = 0 := by omega
          rw [ite_eq_left hp, ite_eq_left hpj]; rfl
        · have hpj : ¬ (jj.val % 2 = 0) := by omega
          rw [ite_eq_right hp, ite_eq_right hpj]; rfl
      · rw [ite_eq_right heq, ite_eq_right heq]
        by_cases h1 : ii.val + 1 = jj.val
        · rw [ite_eq_left h1, ite_eq_left h1]
          by_cases hp : ii.val % 2 = 0
          · have hpj : ¬ (jj.val % 2 = 0) := by omega
            have hyes : ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val) := ⟨hp, Or.inl h1⟩
            rw [ite_eq_left hyes, ite_eq_left hp, ite_eq_left hp, ite_eq_right hpj]; rfl
          · have hpj : jj.val % 2 = 0 := by omega
            have hnot : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
            rw [ite_eq_right hnot, ite_eq_right hp, ite_eq_right hp, ite_eq_left hpj]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : jj.val + 1 = ii.val
          · rw [ite_eq_left h2, ite_eq_left h2]
            by_cases hp : ii.val % 2 = 0
            · have hpj : ¬ (jj.val % 2 = 0) := by omega
              have hyes : ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val) := ⟨hp, Or.inr h2⟩
              rw [ite_eq_left hyes, ite_eq_left hp, ite_eq_right hpj, ite_eq_right hpj]; rfl
            · have hpj : jj.val % 2 = 0 := by omega
              have hnot : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
              rw [ite_eq_right hnot, ite_eq_right hp, ite_eq_left hpj, ite_eq_left hpj]; rfl
          · have hnot : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
            rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hnot]
            by_cases hp : ii.val % 2 = 0 <;> by_cases hpj : jj.val % 2 = 0 <;>
              simp only [hp, hpj, ↓reduceIte] <;> rfl
  -- Take determinants and cancel `(-δ)^n` via `R5.mul_delta_pow_cancel`!
  rw [hL5R]
  have hdet_eq : CRing.mul (det P5) (det L5R) = CRing.mul (det P5) (det D5) := by
    have h := congrArg det hPL
    rw [det_mul, det_mul, CRing.mul_comm (det D5) (det P5)] at h; exact h
  rw [hdetP5] at hdet_eq
  have hflip : CRing.mul (CRing.pow (R5.ofInt (-1)) n) (CRing.pow (CRing.neg R5.delta) n) = CRing.pow R5.delta n := by
    rw [← CRing.mul_pow]; rfl
  have hscaled := congrArg (CRing.mul (CRing.pow (R5.ofInt (-1)) n)) hdet_eq
  rw [← CRing.mul_assoc, ← CRing.mul_assoc, hflip] at hscaled
  have hdetL : det L5R = det D5 := R5.mul_delta_pow_cancel n hscaled
  rw [hdetL]
  dsimp only [D5]
  rw [det_blockUpper]
  have hprodα : ∀ i : Nat, CRing.mul (if i % 2 = 0 then R5.ofInt (-1) else CRing.neg α)
                                     (if i % 2 = 0 then CRing.neg α else R5.ofInt (-1)) = α := by
    intro i; by_cases hp : i % 2 = 0
    · rw [ite_eq_left hp, ite_eq_left hp]; rfl
    · rw [ite_eq_right hp, ite_eq_right hp]; rfl
  have hprodβ : ∀ i : Nat, CRing.mul (if i % 2 = 0 then R5.ofInt (-1) else CRing.neg β)
                                     (if i % 2 = 0 then CRing.neg β else R5.ofInt (-1)) = β := by
    intro i; by_cases hp : i % 2 = 0
    · rw [ite_eq_left hp, ite_eq_left hp]; rfl
    · rw [ite_eq_right hp, ite_eq_right hp]; rfl
  have hsub : n + 1 = k := by omega
  rw [det_tridiag (R := R5) (R5.ofInt 4) α _ _ hprodα n,
      det_tridiag (R := R5) (R5.ofInt 4) β _ _ hprodβ n, hsub]

theorem det_oddInt_five_rec (k : Nat) (hk : 5 ≤ k) :
    det (oddIntLaplacian 5 k) =
    16 * det (oddIntLaplacian 5 (k - 1)) - 46 * det (oddIntLaplacian 5 (k - 2)) +
    16 * det (oddIntLaplacian 5 (k - 3)) - det (oddIntLaplacian 5 (k - 4)) := by
  apply R5.ofInt_injective
  let m := k - 4
  have hm0 : m = k - 4 := rfl
  have hm1 : m + 1 = k - 3 := by omega
  have hm2 : m + 2 = k - 2 := by omega
  have hm3 : m + 3 = k - 1 := by omega
  have hm4 : m + 4 = k := by omega
  have hrec := tridiagSeq_hadamard_rec (R := R5) R5.alpha ⟨3, -1⟩ m
  dsimp only at hrec
  have hc4 : CRing.ofInt (R := R5) 4 = R5.ofInt 4 := (R5.ofInt_eq_cring 4).symm
  have hc16 : CRing.ofInt (R := R5) 16 = R5.ofInt 16 := (R5.ofInt_eq_cring 16).symm
  have hc2 : CRing.ofInt (R := R5) 2 = R5.ofInt 2 := (R5.ofInt_eq_cring 2).symm
  rw [hc4, hc16, hc2] at hrec
  have hs : CRing.add R5.alpha (⟨3, -1⟩ : R5) = R5.ofInt 3 := rfl
  have hq : CRing.mul R5.alpha (⟨3, -1⟩ : R5) = R5.ofInt 1 := rfl
  rw [hs, hq] at hrec
  have h46 : CRing.sub (CRing.mul (R5.ofInt 16) (R5.ofInt 3)) (CRing.mul (R5.ofInt 2) (R5.ofInt 1)) = R5.ofInt 46 := rfl
  have h16 : CRing.mul (R5.ofInt 16) (R5.ofInt 1) = R5.ofInt 16 := rfl
  have h1 : CRing.mul (R5.ofInt 1) (R5.ofInt 1) = R5.ofInt 1 := rfl
  rw [h46, h16, h1, hm4, hm3, hm2, hm1, hm0,
      ← det_oddInt_five_R5 k (by omega),
      ← det_oddInt_five_R5 (k - 1) (by omega),
      ← det_oddInt_five_R5 (k - 2) (by omega),
      ← det_oddInt_five_R5 (k - 3) (by omega),
      ← det_oddInt_five_R5 (k - 4) (by omega)] at hrec
  rw [← R5.ofInt_mul, ← R5.ofInt_mul, ← R5.ofInt_mul, ← R5.ofInt_mul,
      ← R5.ofInt_add, ← R5.ofInt_add, ← R5.ofInt_add] at hrec
  have hInt := R5.ofInt_injective hrec
  exact congrArg R5.ofInt (by omega)

/-- **Conjecture 4 (OEIS A400778)**:
    `T(5, k) = 256 * T(5, k - 1) - 11776 * T(5, k - 2) + 65536 * T(5, k - 3) - 65536 * T(5, k - 4)`
    for all `k ≥ 5` (hence for all `k ≥ 6`). -/
theorem T_five_rec (k : Nat) (hk : 5 ≤ k) :
    (T 5 k : Int) =
    256 * (T 5 (k - 1) : Int) - 11776 * (T 5 (k - 2) : Int) +
    65536 * (T 5 (k - 3) : Int) - 65536 * (T 5 (k - 4) : Int) := by
  have hT : ∀ r : Nat, 1 ≤ r → (T 5 r : Int) = (16 : Int) ^ (r - 1) * det (oddIntLaplacian 5 r) := by
    intro r hr
    rw [T_master 5 r (by omega) hr]
    have hev : evenIntCount 5 r = 2 * (r - 1) := by unfold evenIntCount; omega
    rw [hev]
    have h16 : ∀ s : Nat, (4 : Int) ^ (2 * s) = (16 : Int) ^ s := by
      intro s; induction s with
      | zero => rfl
      | succ u ih =>
        have h2 : 2 * (u + 1) = 2 * u + 1 + 1 := by omega
        rw [h2, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]; rfl
    rw [h16 (r - 1)]
  rw [hT k (by omega), hT (k - 1) (by omega), hT (k - 2) (by omega),
      hT (k - 3) (by omega), hT (k - 4) (by omega), det_oddInt_five_rec k hk]
  have h1 : k - 1 - 1 = k - 2 := by omega
  have h2 : k - 2 - 1 = k - 3 := by omega
  have h3 : k - 3 - 1 = k - 4 := by omega
  have h4 : k - 4 - 1 = k - 5 := by omega
  rw [h1, h2, h3, h4]
  let P : Int := (16 : Int) ^ (k - 5)
  have hp4 : (16 : Int) ^ (k - 4) = 16 * P := by
    have h : k - 4 = (k - 5) + 1 := by omega
    rw [h, Int.pow_succ, Int.mul_comm]
  have hp3 : (16 : Int) ^ (k - 3) = 256 * P := by
    have h : k - 3 = (k - 4) + 1 := by omega
    have h16 : (16 : Int) * 16 = 256 := by decide
    rw [h, Int.pow_succ, hp4, Int.mul_comm _ 16, ← Int.mul_assoc, h16]
  have hp2 : (16 : Int) ^ (k - 2) = 4096 * P := by
    have h : k - 2 = (k - 3) + 1 := by omega
    have h16 : (16 : Int) * 256 = 4096 := by decide
    rw [h, Int.pow_succ, hp3, Int.mul_comm _ 16, ← Int.mul_assoc, h16]
  have hp1 : (16 : Int) ^ (k - 1) = 65536 * P := by
    have h : k - 1 = (k - 2) + 1 := by omega
    have h16 : (16 : Int) * 4096 = 65536 := by decide
    rw [h, Int.pow_succ, hp2, Int.mul_comm _ 16, ← Int.mul_assoc, h16]
  rw [hp1, hp2, hp3, hp4]
  let d1 := det (oddIntLaplacian 5 (k - 1))
  let d2 := det (oddIntLaplacian 5 (k - 2))
  let d3 := det (oddIntLaplacian 5 (k - 3))
  let d4 := det (oddIntLaplacian 5 (k - 4))
  change 65536 * P * (16 * d1 - 46 * d2 + 16 * d3 - d4) =
         256 * (4096 * P * d1) - 11776 * (256 * P * d2) + 65536 * (16 * P * d3) - 65536 * (P * d4)
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
  have t1 : 65536 * P * (16 * d1) = 256 * (4096 * P * d1) := by
    have hn : (65536 : Int) * 16 = 256 * 4096 := by decide
    rw [Int.mul_assoc 65536, Int.mul_left_comm P 16, ← Int.mul_assoc 65536 16,
        ← Int.mul_assoc 256, ← Int.mul_assoc 256 4096, hn, ← Int.mul_assoc]
  have t2 : 65536 * P * (46 * d2) = 11776 * (256 * P * d2) := by
    have hn : (65536 : Int) * 46 = 11776 * 256 := by decide
    rw [Int.mul_assoc 65536, Int.mul_left_comm P 46, ← Int.mul_assoc 65536 46,
        ← Int.mul_assoc 11776, ← Int.mul_assoc 11776 256, hn, ← Int.mul_assoc]
  have t3 : 65536 * P * (16 * d3) = 65536 * (16 * P * d3) := by
    rw [Int.mul_assoc 65536, Int.mul_left_comm P 16, ← Int.mul_assoc 65536 16,
        ← Int.mul_assoc 65536, ← Int.mul_assoc 65536 16, ← Int.mul_assoc]
  have t4 : 65536 * P * d4 = 65536 * (P * d4) := Int.mul_assoc 65536 P d4
  rw [t1, t2, t3, t4]

/-! ### Section 6: Conjecture 5 (`m = 6`) -/

/-- Vertical block concatenation `[[A], [B]]`. -/
def vBlock {R : Type} {p q r : Nat} (A : Mat R p r) (B : Mat R q r) : Mat R (p + q) r :=
  fun i j => if hi : i.val < p then A ⟨i.val, hi⟩ j else B ⟨i.val - p, by omega⟩ j

/-- Horizontal block concatenation `[A, B]`. -/
def hBlock {R : Type} {p r s : Nat} (A : Mat R p r) (B : Mat R p s) : Mat R p (r + s) :=
  fun i j => if hj : j.val < r then A i ⟨j.val, hj⟩ else B i ⟨j.val - r, by omega⟩

theorem blockMat_mul_vBlock {R : Type} [CRing R] {p q r s u : Nat}
    (A : Mat R p r) (B : Mat R p s) (C : Mat R q r) (D : Mat R q s)
    (X : Mat R r u) (Y : Mat R s u) :
    matMul (blockMat A B C D) (vBlock X Y) =
    vBlock (matAdd (matMul A X) (matMul B Y)) (matAdd (matMul C X) (matMul D Y)) := by
  funext i j; simp only [matMul, blockMat, vBlock, matAdd]; rw [finSum_append]
  by_cases hi : i.val < p <;> simp only [hi, ↓reduceDIte]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t; have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t; have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem hBlock_mul_blockMat {R : Type} [CRing R] {p r s u v : Nat}
    (X : Mat R p r) (Y : Mat R p s)
    (A : Mat R r u) (B : Mat R r v) (C : Mat R s u) (D : Mat R s v) :
    matMul (hBlock X Y) (blockMat A B C D) =
    hBlock (matAdd (matMul X A) (matMul Y C)) (matAdd (matMul X B) (matMul Y D)) := by
  funext i j; simp only [matMul, blockMat, hBlock, matAdd]; rw [finSum_append]
  by_cases hj : j.val < u <;> simp only [hj, ↓reduceDIte]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t; have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t; have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem vBlock_mul_hBlock {R : Type} [CRing R] {p q r u v : Nat}
    (X : Mat R p r) (Y : Mat R q r) (A : Mat R r u) (B : Mat R r v) :
    matMul (vBlock X Y) (hBlock A B) =
    blockMat (matMul X A) (matMul X B) (matMul Y A) (matMul Y B) := by
  funext i j; simp only [matMul, vBlock, hBlock, blockMat]
  by_cases hi : i.val < p <;> by_cases hj : j.val < u <;> simp only [hi, hj, ↓reduceDIte]

theorem hBlock_mul_vBlock {R : Type} [CRing R] {p r s u : Nat}
    (X : Mat R p r) (Y : Mat R p s) (A : Mat R r u) (B : Mat R s u) :
    matMul (hBlock X Y) (vBlock A B) = matAdd (matMul X A) (matMul Y B) := by
  funext i j; simp only [matMul, hBlock, vBlock, matAdd]; rw [finSum_append]
  congr 1
  · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
  · apply finSum_congr; intro t; have hge : ¬ (r + t.val < r) := by omega
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem vBlock_mul {R : Type} [CRing R] {p q r s : Nat}
    (X : Mat R p r) (Y : Mat R q r) (Z : Mat R r s) :
    matMul (vBlock X Y) Z = vBlock (matMul X Z) (matMul Y Z) := by
  funext i j; simp only [matMul, vBlock]
  by_cases hi : i.val < p <;> simp only [hi, ↓reduceDIte]

theorem mul_hBlock {R : Type} [CRing R] {p r u v : Nat}
    (Z : Mat R p r) (A : Mat R r u) (B : Mat R r v) :
    matMul Z (hBlock A B) = hBlock (matMul Z A) (matMul Z B) := by
  funext i j; simp only [matMul, hBlock]
  by_cases hj : j.val < u <;> simp only [hj, ↓reduceDIte]

theorem blockMat_add {R : Type} [CRing R] {p q r s : Nat}
    (A1 A2 : Mat R p r) (B1 B2 : Mat R p s) (C1 C2 : Mat R q r) (D1 D2 : Mat R q s) :
    matAdd (blockMat A1 B1 C1 D1) (blockMat A2 B2 C2 D2) =
    blockMat (matAdd A1 A2) (matAdd B1 B2) (matAdd C1 C2) (matAdd D1 D2) := by
  funext i j; simp only [matAdd, blockMat]
  by_cases hi : i.val < p <;> by_cases hj : j.val < r <;> simp only [hi, hj, ↓reduceDIte]

theorem vBlock_add {R : Type} [CRing R] {p q r : Nat}
    (X1 X2 : Mat R p r) (Y1 Y2 : Mat R q r) :
    matAdd (vBlock X1 Y1) (vBlock X2 Y2) = vBlock (matAdd X1 X2) (matAdd Y1 Y2) := by
  funext i j; simp only [matAdd, vBlock]
  by_cases hi : i.val < p <;> simp only [hi, ↓reduceDIte]

theorem hBlock_add {R : Type} [CRing R] {p r s : Nat}
    (X1 X2 : Mat R p r) (Y1 Y2 : Mat R p s) :
    matAdd (hBlock X1 Y1) (hBlock X2 Y2) = hBlock (matAdd X1 X2) (matAdd Y1 Y2) := by
  funext i j; simp only [matAdd, hBlock]
  by_cases hj : j.val < r <;> simp only [hj, ↓reduceDIte]

/-- Coordinate map for `O_int(6, k)` partitioned into `((k - 1) + (k - 1)) + (k - 1) / 2`. -/
def coord6 (k : Nat) : Fin (((k - 1) + (k - 1)) + (k - 1) / 2) → Nat × Nat :=
  fun x =>
    if x.val < k - 1 then
      (if x.val % 2 = 0 then 2 else 1, x.val + 1)
    else if x.val < (k - 1) + (k - 1) then
      (if (x.val - (k - 1)) % 2 = 0 then 4 else 3, (x.val - (k - 1)) + 1)
    else
      (5, 2 * (x.val - ((k - 1) + (k - 1))) + 2)

theorem det_oddInt_six (k : Nat) (hk : 1 ≤ k) :
    det (oddIntLaplacian 6 k) =
    tridiagSeq (4 : Int) 3 k * tridiagSeq (4 : Int) 1 k * (4 : Int) ^ ((k - 1) / 2) := by
  let n := k - 1
  let c := n / 2
  have hn_def : n = k - 1 := rfl
  have hc_def : c = n / 2 := rfl
  have hN : (oddIntList 6 k).length = (n + n) + c := by
    rw [oddIntList_length 6 k (by omega) hk]; omega
  have hmem : ∀ j : Fin ((n + n) + c),
      1 ≤ (coord6 k j).1 ∧ (coord6 k j).1 ≤ 6 - 1 ∧
      1 ≤ (coord6 k j).2 ∧ (coord6 k j).2 ≤ k - 1 ∧
      ((coord6 k j).1 + (coord6 k j).2) % 2 = 1 := by
    intro j; unfold coord6
    by_cases h1 : j.val < k - 1
    · rw [ite_eq_left h1]
      by_cases hp : j.val % 2 = 0
      · rw [ite_eq_left hp]; dsimp only; omega
      · rw [ite_eq_right hp]; dsimp only; omega
    · rw [ite_eq_right h1]
      by_cases h2 : j.val < (k - 1) + (k - 1)
      · rw [ite_eq_left h2]
        by_cases hp : (j.val - (k - 1)) % 2 = 0
        · rw [ite_eq_left hp]; dsimp only; omega
        · rw [ite_eq_right hp]; dsimp only; omega
      · rw [ite_eq_right h2]; dsimp only; omega
  have hinj : ∀ j1 j2 : Fin ((n + n) + c), coord6 k j1 = coord6 k j2 → j1 = j2 := by
    intro j1 j2 h; unfold coord6 at h
    by_cases a1 : j1.val < k - 1
    · rw [ite_eq_left a1] at h
      by_cases a2 : j2.val < k - 1
      · rw [ite_eq_left a2] at h; have hC := congrArg Prod.snd h; exact Fin.ext (by omega)
      · rw [ite_eq_right a2] at h
        by_cases b2 : j2.val < (k - 1) + (k - 1)
        · rw [ite_eq_left b2] at h; have hR := congrArg Prod.fst h
          by_cases p1 : j1.val % 2 = 0 <;> by_cases p2 : (j2.val - (k - 1)) % 2 = 0 <;>
            simp only [p1, p2, ↓reduceIte] at hR <;> omega
        · rw [ite_eq_right b2] at h; have hR := congrArg Prod.fst h
          by_cases p1 : j1.val % 2 = 0 <;> simp only [p1, ↓reduceIte] at hR <;> omega
    · rw [ite_eq_right a1] at h
      by_cases b1 : j1.val < (k - 1) + (k - 1)
      · rw [ite_eq_left b1] at h
        by_cases a2 : j2.val < k - 1
        · rw [ite_eq_left a2] at h; have hR := congrArg Prod.fst h
          by_cases p1 : (j1.val - (k - 1)) % 2 = 0 <;> by_cases p2 : j2.val % 2 = 0 <;>
            simp only [p1, p2, ↓reduceIte] at hR <;> omega
        · rw [ite_eq_right a2] at h
          by_cases b2 : j2.val < (k - 1) + (k - 1)
          · rw [ite_eq_left b2] at h; have hC := congrArg Prod.snd h; exact Fin.ext (by omega)
          · rw [ite_eq_right b2] at h; have hR := congrArg Prod.fst h
            by_cases p1 : (j1.val - (k - 1)) % 2 = 0 <;> simp only [p1, ↓reduceIte] at hR <;> omega
      · rw [ite_eq_right b1] at h
        by_cases a2 : j2.val < k - 1
        · rw [ite_eq_left a2] at h; have hR := congrArg Prod.fst h
          by_cases p2 : j2.val % 2 = 0 <;> simp only [p2, ↓reduceIte] at hR <;> omega
        · rw [ite_eq_right a2] at h
          by_cases b2 : j2.val < (k - 1) + (k - 1)
          · rw [ite_eq_left b2] at h; have hR := congrArg Prod.fst h
            by_cases p2 : (j2.val - (k - 1)) % 2 = 0 <;> simp only [p2, ↓reduceIte] at hR <;> omega
          · rw [ite_eq_right b2] at h; have hC := congrArg Prod.snd h; exact Fin.ext (by omega)
  rw [det_oddIntLaplacian_eq_coord 6 k ((n + n) + c) hN (coord6 k) hmem hinj]
  -- Define all sub-block matrices!
  let A : Mat Int n n := tridiagMat n (4 : Int) (fun _ => -1) (fun _ => -1)
  let B : Mat Int n n := fun i j => if i.val % 2 = 0 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0
  let C : Mat Int n n := fun i j => if i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0
  let W : Mat Int n c := fun i s => if i.val = 2 * s.val ∨ i.val = 2 * s.val + 2 then -1 else 0
  let U : Mat Int n c := matU4 n
  let d2 : Fin n → Int := fun j => if j.val % 2 = 0 then 1 else 2
  let d12 : Fin n → Int := fun j => if j.val % 2 = 0 then -1 else 0
  let T3 : Mat Int n n := tridiagMat n (4 : Int)
    (fun j => if j % 2 = 0 then -1 else -3)
    (fun j => if j % 2 = 0 then -3 else -1)
  let L6 : Mat Int ((n + n) + c) ((n + n) + c) :=
    blockMat (blockMat A B C A) (vBlock (matZero n c) W) (hBlock (matZero c n) (matTrans W)) (matSmul (4 : Int) (matId c))
  let P6 : Mat Int ((n + n) + c) ((n + n) + c) :=
    blockMat (blockMat (matId n) (matDiag d2) (matId n) (matDiag d12))
             (vBlock U (matNeg U))
             (hBlock (matTrans U) (matNeg (matTrans U)))
             (matId c)
  let D6 : Mat Int ((n + n) + c) ((n + n) + c) :=
    blockMat (blockMat T3 (matZero n n) (matZero n n) A)
             (matZero (n + n) c) (matZero c (n + n)) (matSmul (4 : Int) (matId c))
  -- Step 1: `coordLaplacian (coord6 k) = L6`
  have hL6 : coordLaplacian (coord6 k) = L6 := by
    funext i j
    simp only [coordLaplacian, coord6, L6, blockMat, vBlock, hBlock, A, B, C, W, tridiagMat,
               matTrans, matZero, matSmul, matId]
    by_cases hi2 : i.val < n + n <;> by_cases hj2 : j.val < n + n
    · have hi2' : i.val < (k - 1) + (k - 1) := hi2
      have hj2' : j.val < (k - 1) + (k - 1) := hj2
      simp only [hi2, hj2, ↓reduceDIte]
      by_cases hi1 : i.val < n <;> by_cases hj1 : j.val < n
      · have hi1' : i.val < k - 1 := hi1; have hj1' : j.val < k - 1 := hj1
        simp only [hi1, hj1, hi1', hj1', ↓reduceDIte, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          rw [ite_eq_right hij, ite_eq_right hne]
          by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
          · have hR : (if i.val % 2 = 0 then 2 else 1) + 1 = (if j.val % 2 = 0 then 2 else 1) ∨
                      (if j.val % 2 = 0 then 2 else 1) + 1 = (if i.val % 2 = 0 then 2 else 1) := by
              by_cases p1 : i.val % 2 = 0
              · have p2 : j.val % 2 ≠ 0 := by omega
                rw [ite_eq_left p1, ite_eq_right p2]; omega
              · have p2 : j.val % 2 = 0 := by omega
                rw [ite_eq_right p1, ite_eq_left p2]; omega
            rw [ite_eq_left ⟨hR, by omega⟩]
            rcases hadj with h1 | h2
            · rw [ite_eq_left h1]
            · rw [ite_eq_right (by omega), ite_eq_left h2]
          · rw [ite_eq_right (fun (h : _ ∧ _) => by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · have hi1' : i.val < k - 1 := hi1; have hj1' : ¬ (j.val < k - 1) := hj1
        simp only [hi1, hj1, hi1', hj1', hj2', ↓reduceDIte, ↓reduceIte]
        have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
        rw [ite_eq_right hij]
        by_cases hcond : i.val % 2 = 0 ∧ (i.val + 1 = j.val - n ∨ j.val - n + 1 = i.val)
        · have p1 : i.val % 2 = 0 := hcond.1
          have p2 : ¬ ((j.val - (k - 1)) % 2 = 0) := by omega
          have hRC : ((if i.val % 2 = 0 then 2 else 1) + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                      (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if i.val % 2 = 0 then 2 else 1)) ∧
                     (i.val + 1 + 1 = j.val - (k - 1) + 1 ∨ j.val - (k - 1) + 1 + 1 = i.val + 1) := by
            rw [ite_eq_left p1, ite_eq_right p2]; omega
          rw [ite_eq_left hRC, ite_eq_left hcond]
        · have hnot : ¬ (((if i.val % 2 = 0 then 2 else 1) + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                          (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if i.val % 2 = 0 then 2 else 1)) ∧
                         (i.val + 1 + 1 = j.val - (k - 1) + 1 ∨ j.val - (k - 1) + 1 + 1 = i.val + 1)) := by
            intro h; by_cases p1 : i.val % 2 = 0 <;> by_cases p2 : (j.val - (k - 1)) % 2 = 0 <;>
              simp only [p1, p2, ↓reduceIte] at h <;> omega
          rw [ite_eq_right hnot, ite_eq_right hcond]
      · have hi1' : ¬ (i.val < k - 1) := hi1; have hj1' : j.val < k - 1 := hj1
        simp only [hi1, hj1, hi1', hj1', hi2', ↓reduceDIte, ↓reduceIte]
        have hij : i ≠ j := fun h => hi1 (h ▸ hj1)
        rw [ite_eq_right hij]
        by_cases hcond : (i.val - n) % 2 = 1 ∧ (i.val - n + 1 = j.val ∨ j.val + 1 = i.val - n)
        · have p1 : ¬ ((i.val - (k - 1)) % 2 = 0) := by omega
          have p2 : j.val % 2 = 0 := by omega
          have hRC : ((if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if j.val % 2 = 0 then 2 else 1) ∨
                      (if j.val % 2 = 0 then 2 else 1) + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3)) ∧
                     (i.val - (k - 1) + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val - (k - 1) + 1) := by
            rw [ite_eq_right p1, ite_eq_left p2]; omega
          rw [ite_eq_left hRC, ite_eq_left hcond]
        · have hnot : ¬ (((if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if j.val % 2 = 0 then 2 else 1) ∨
                          (if j.val % 2 = 0 then 2 else 1) + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3)) ∧
                         (i.val - (k - 1) + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val - (k - 1) + 1)) := by
            intro h; by_cases p1 : (i.val - (k - 1)) % 2 = 0 <;> by_cases p2 : j.val % 2 = 0 <;>
              simp only [p1, p2, ↓reduceIte] at h <;> omega
          rw [ite_eq_right hnot, ite_eq_right hcond]
      · have hi1' : ¬ (i.val < k - 1) := hi1; have hj1' : ¬ (j.val < k - 1) := hj1
        simp only [hi1, hj1, hi1', hj1', hi2', hj2', ↓reduceDIte, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : i.val - n ≠ j.val - n := fun hv => hij (Fin.ext (by omega))
          rw [ite_eq_right hij, ite_eq_right hne]
          by_cases hadj : i.val - n + 1 = j.val - n ∨ j.val - n + 1 = i.val - n
          · have hR : (if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                      (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3) := by
              by_cases p1 : (i.val - (k - 1)) % 2 = 0
              · have p2 : (j.val - (k - 1)) % 2 ≠ 0 := by omega
                rw [ite_eq_left p1, ite_eq_right p2]; omega
              · have p2 : (j.val - (k - 1)) % 2 = 0 := by omega
                rw [ite_eq_right p1, ite_eq_left p2]; omega
            rw [ite_eq_left ⟨hR, by omega⟩]
            rcases hadj with h1 | h2
            · rw [ite_eq_left h1]
            · rw [ite_eq_right (by omega), ite_eq_left h2]
          · rw [ite_eq_right (fun (h : _ ∧ _) => by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · have hi2' : i.val < (k - 1) + (k - 1) := hi2
      have hj1' : ¬ (j.val < k - 1) := by omega
      have hj2' : ¬ (j.val < (k - 1) + (k - 1)) := hj2
      have hij : i ≠ j := fun h => hj2 (h ▸ hi2)
      simp only [hi2, hj2, hj1', hj2', hij, ↓reduceDIte, ↓reduceIte]
      by_cases hi1 : i.val < n
      · have hi1' : i.val < k - 1 := hi1
        simp only [hi1, hi1', ↓reduceDIte, ↓reduceIte]
        have hnot : ¬ (((if i.val % 2 = 0 then 2 else 1) + 1 = 5 ∨ 5 + 1 = (if i.val % 2 = 0 then 2 else 1)) ∧
                       (i.val + 1 + 1 = 2 * (j.val - ((k - 1) + (k - 1))) + 2 ∨
                        2 * (j.val - ((k - 1) + (k - 1))) + 2 + 1 = i.val + 1)) := by
          intro h; by_cases p1 : i.val % 2 = 0 <;> simp only [p1, ↓reduceIte] at h <;> omega
        rw [ite_eq_right hnot]; rfl
      · have hi1' : ¬ (i.val < k - 1) := hi1
        simp only [hi1, hi1', hi2', ↓reduceDIte, ↓reduceIte]
        by_cases hW : i.val - n = 2 * (j.val - (n + n)) ∨ i.val - n = 2 * (j.val - (n + n)) + 2
        · have p1 : (i.val - (k - 1)) % 2 = 0 := by omega
          have hRC : ((if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = 5 ∨
                      5 + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3)) ∧
                     (i.val - (k - 1) + 1 + 1 = 2 * (j.val - ((k - 1) + (k - 1))) + 2 ∨
                      2 * (j.val - ((k - 1) + (k - 1))) + 2 + 1 = i.val - (k - 1) + 1) := by
            rw [ite_eq_left p1]; omega
          rw [ite_eq_left hRC, ite_eq_left hW]
        · have hnot : ¬ (((if (i.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = 5 ∨
                          5 + 1 = (if (i.val - (k - 1)) % 2 = 0 then 4 else 3)) ∧
                         (i.val - (k - 1) + 1 + 1 = 2 * (j.val - ((k - 1) + (k - 1))) + 2 ∨
                          2 * (j.val - ((k - 1) + (k - 1))) + 2 + 1 = i.val - (k - 1) + 1)) := by
            intro h; omega
          rw [ite_eq_right hnot, ite_eq_right hW]
    · have hj2' : j.val < (k - 1) + (k - 1) := hj2
      have hi1' : ¬ (i.val < k - 1) := by omega
      have hi2' : ¬ (i.val < (k - 1) + (k - 1)) := hi2
      have hij : i ≠ j := fun h => hi2 (h ▸ hj2)
      simp only [hi2, hj2, hi1', hi2', hij, ↓reduceDIte, ↓reduceIte]
      by_cases hj1 : j.val < n
      · have hj1' : j.val < k - 1 := hj1
        simp only [hj1, hj1', ↓reduceDIte, ↓reduceIte]
        have hnot : ¬ ((5 + 1 = (if j.val % 2 = 0 then 2 else 1) ∨ (if j.val % 2 = 0 then 2 else 1) + 1 = 5) ∧
                       (2 * (i.val - ((k - 1) + (k - 1))) + 2 + 1 = j.val + 1 ∨
                        j.val + 1 + 1 = 2 * (i.val - ((k - 1) + (k - 1))) + 2)) := by
          intro h; by_cases p2 : j.val % 2 = 0 <;> simp only [p2, ↓reduceIte] at h <;> omega
        rw [ite_eq_right hnot]; rfl
      · have hj1' : ¬ (j.val < k - 1) := hj1
        simp only [hj1, hj1', hj2', ↓reduceDIte, ↓reduceIte]
        by_cases hW : j.val - n = 2 * (i.val - (n + n)) ∨ j.val - n = 2 * (i.val - (n + n)) + 2
        · have p2 : (j.val - (k - 1)) % 2 = 0 := by omega
          have hRC : (5 + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                      (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = 5) ∧
                     (2 * (i.val - ((k - 1) + (k - 1))) + 2 + 1 = j.val - (k - 1) + 1 ∨
                      j.val - (k - 1) + 1 + 1 = 2 * (i.val - ((k - 1) + (k - 1))) + 2) := by
            rw [ite_eq_left p2]; omega
          rw [ite_eq_left hRC, ite_eq_left hW]
        · have hnot : ¬ ((5 + 1 = (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) ∨
                          (if (j.val - (k - 1)) % 2 = 0 then 4 else 3) + 1 = 5) ∧
                         (2 * (i.val - ((k - 1) + (k - 1))) + 2 + 1 = j.val - (k - 1) + 1 ∨
                          j.val - (k - 1) + 1 + 1 = 2 * (i.val - ((k - 1) + (k - 1))) + 2)) := by
            intro h; omega
          rw [ite_eq_right hnot, ite_eq_right hW]
    · have hi1' : ¬ (i.val < k - 1) := by omega
      have hj1' : ¬ (j.val < k - 1) := by omega
      have hi2' : ¬ (i.val < (k - 1) + (k - 1)) := hi2
      have hj2' : ¬ (j.val < (k - 1) + (k - 1)) := hj2
      simp only [hi2, hj2, hi1', hj1', hi2', hj2', ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · have hne : (⟨i.val - (n + n), by omega⟩ : Fin c) ≠ ⟨j.val - (n + n), by omega⟩ := fun h => by
          apply hij; have hv := congrArg (Fin.val : Fin c → Nat) h; dsimp only at hv; exact Fin.ext (by omega)
        rw [ite_eq_right hij, ite_eq_right (by omega), ite_eq_right hne]; rfl
  -- Step 2: Elementary sub-block algebraic identities!
  have hUtU : matMul (matTrans U) U = matId c := by
    funext s t; simp only [matMul, matTrans, U, matU4, matId]
    have hlt : 2 * s.val + 1 < n := by omega
    rw [finSum_single ⟨2 * s.val + 1, hlt⟩]
    · simp only [↓reduceIte]
      by_cases hst : s = t
      · subst hst; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · have hne : 2 * s.val + 1 ≠ 2 * t.val + 1 := fun h => hst (Fin.ext (by omega))
        rw [ite_eq_right hne, ite_eq_right hst]; rfl
    · intro x hx; have hne : x.val ≠ 2 * s.val + 1 := fun h => hx (Fin.ext h)
      rw [ite_eq_right hne]; exact Int.zero_mul _
  have hU_Wt : matMul U (matTrans W) = C := by
    funext i j; simp only [matMul, U, matU4, matTrans, W, C]
    by_cases hp : i.val % 2 = 0
    · have hz : ∀ s : Fin c, CRing.mul (if i.val = 2 * s.val + 1 then (1 : Int) else 0)
                  (if j.val = 2 * s.val ∨ j.val = 2 * s.val + 2 then (-1 : Int) else 0) = CRing.zero := by
        intro s; rw [ite_eq_right (by omega)]; exact Int.zero_mul _
      rw [finSum_congr hz, finSum_zero, ite_eq_right (by omega)]; rfl
    · have hsi : i.val / 2 < c := by omega
      rw [finSum_single ⟨i.val / 2, hsi⟩]
      · dsimp only; rw [ite_eq_left (by omega)]
        change 1 * (if j.val = 2 * (i.val / 2) ∨ j.val = 2 * (i.val / 2) + 2 then (-1 : Int) else 0) = _
        rw [Int.one_mul]
        by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, hadj⟩]
        · rw [ite_eq_right (by omega), ite_eq_right (fun (h : _ ∧ _) => hadj h.2)]
      · intro s hs; have hne : i.val ≠ 2 * s.val + 1 := fun h => hs (Fin.ext (by dsimp only; omega))
        rw [ite_eq_right hne]; exact Int.zero_mul _
  have h1m : ∀ x : Int, CRing.mul (1 : Int) x = x := Int.one_mul
  have hUt_A : matMul (matTrans U) A = matAdd (matSmul (4 : Int) (matTrans U)) (matTrans W) := by
    funext s j; simp only [matMul, matAdd, matSmul, matTrans, U, matU4, A, W, tridiagMat]
    have hs_lt : 2 * s.val + 1 < n := by omega
    rw [finSum_single ⟨2 * s.val + 1, hs_lt⟩]
    · dsimp only; rw [ite_eq_left rfl, h1m]
      by_cases heq : 2 * s.val + 1 = j.val
      · have heq' : j.val = 2 * s.val + 1 := heq.symm
        have hnotW : ¬ (j.val = 2 * s.val ∨ j.val = 2 * s.val + 2) := by omega
        rw [ite_eq_left heq, ite_eq_left heq', ite_eq_right hnotW]; decide
      · have heq' : ¬ (j.val = 2 * s.val + 1) := fun h => heq h.symm
        rw [ite_eq_right heq, ite_eq_right heq']
        by_cases h1 : j.val = 2 * s.val + 2
        · rw [ite_eq_left (by omega), ite_eq_left (Or.inr h1)]; decide
        · by_cases h2 : j.val = 2 * s.val
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (Or.inl h2)]; decide
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · intro x hx; have hne : x.val ≠ 2 * s.val + 1 := fun h => hx (Fin.ext h)
      rw [ite_eq_right hne]; exact Int.zero_mul _
  have hUt_B : matMul (matTrans U) B = matZero c n := by
    funext s j; simp only [matMul, matTrans, U, matU4, B, matZero]
    have hs_lt : 2 * s.val + 1 < n := by omega
    rw [finSum_single ⟨2 * s.val + 1, hs_lt⟩]
    · dsimp only; rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact Int.mul_zero _
    · intro x hx; have hne : x.val ≠ 2 * s.val + 1 := fun h => hx (Fin.ext h)
      rw [ite_eq_right hne]; exact Int.zero_mul _
  have hUt_C : matMul (matTrans U) C = matTrans W := by
    funext s j; simp only [matMul, matTrans, U, matU4, C, W]
    have hs_lt : 2 * s.val + 1 < n := by omega
    rw [finSum_single ⟨2 * s.val + 1, hs_lt⟩]
    · dsimp only; rw [ite_eq_left rfl, h1m]
      by_cases hW : j.val = 2 * s.val ∨ j.val = 2 * s.val + 2
      · rw [ite_eq_left (by omega), ite_eq_left hW]
      · rw [ite_eq_right (by omega), ite_eq_right hW]
    · intro x hx; have hne : x.val ≠ 2 * s.val + 1 := fun h => hx (Fin.ext h)
      rw [ite_eq_right hne]; exact Int.zero_mul _
  have hUt_W : matMul (matTrans U) W = matZero c c := by
    funext s t; simp only [matMul, matTrans, U, matU4, W, matZero]
    have hs_lt : 2 * s.val + 1 < n := by omega
    rw [finSum_single ⟨2 * s.val + 1, hs_lt⟩]
    · dsimp only; rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact Int.mul_zero _
    · intro x hx; have hne : x.val ≠ 2 * s.val + 1 := fun h => hx (Fin.ext h)
      rw [ite_eq_right hne]; exact Int.zero_mul _
  have hUt_D2 : matMul (matTrans U) (matDiag d2) = matSmul (2 : Int) (matTrans U) := by
    funext s j; rw [matMul_diag]; simp only [matSmul, matTrans, U, matU4, d2]
    by_cases hj : j.val = 2 * s.val + 1
    · rw [ite_eq_left hj, ite_eq_right (by omega)]; decide
    · rw [ite_eq_right hj]; change (0 : Int) * _ = 2 * 0; omega
  -- Step 3: `det P6 ≠ 0` via two lower block-triangular row eliminations `E1`, `E2`!
  have hdetP6_ne : det P6 ≠ 0 := by
    let E1 : Mat Int ((n + n) + c) ((n + n) + c) :=
      blockMat (blockMat (matId n) (matZero n n) (matNeg (matId n)) (matId n))
               (matZero (n + n) c)
               (hBlock (matNeg (matTrans U)) (matZero c n))
               (matId c)
    let E2 : Mat Int ((n + n) + c) ((n + n) + c) :=
      blockMat (matId (n + n))
               (matZero (n + n) c)
               (hBlock (matZero c n) (matSmul (-3 : Int) (matTrans U)))
               (matSmul (2 : Int) (matId c))
    have hdetE1 : det E1 = CRing.one := by
      rw [det_blockLower, det_blockLower, det_id, det_id]; rfl
    have hdetE2 : det E2 = (2 : Int) ^ c := by
      rw [det_blockLower, det_id, CRing.one_mul, det_smul_id, CRing.pow_int]
    let M1 : Mat Int ((n + n) + c) ((n + n) + c) :=
      blockMat (blockMat (matId n) (matDiag d2) (matZero n n) (matSmul (-2 : Int) (matId n)))
               (vBlock U (matSmul (-2 : Int) U))
               (hBlock (matZero c n) (matSmul (-3 : Int) (matTrans U)))
               (matZero c c)
    have hE1P6 : matMul E1 P6 = M1 := by
      dsimp only [E1, P6, M1]
      rw [blockMat_mul, blockMat_mul, blockMat_mul_vBlock, hBlock_mul_blockMat, hBlock_mul_vBlock,
          matMul_zero_left, matMul_zero_left, matMul_zero_left, matMul_zero_left,
          matMul_zero_left, matMul_zero_left, matMul_zero_left, matMul_zero_left,
          matMul_id_left, matMul_id_left, matMul_id_left, matMul_id_left, matMul_id_left,
          matMul_id_left, matMul_id_left, matMul_id_right, matMul_id_right]
      funext i j
      simp only [blockMat, vBlock, hBlock, matAdd, matZero]
      by_cases hi2 : i.val < n + n <;> by_cases hj2 : j.val < n + n <;> simp only [hi2, hj2, ↓reduceDIte]
      · rw [CRing.add_zero]
        by_cases hi1 : i.val < n <;> by_cases hj1 : j.val < n <;> simp only [hi1, hj1, ↓reduceDIte]
        · exact CRing.add_zero _
        · exact CRing.add_zero _
        · exact CRing.neg_add_cancel _
        · have hneg : matMul (matNeg (matId n)) (matDiag d2) ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩ =
                      -(matDiag d2 ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩) := by
            simp only [matMul, matNeg, matId]
            rw [finSum_single ⟨i.val - n, by omega⟩]
            · rw [ite_eq_left rfl]; change (-1 : Int) * _ = _; omega
            · intro t ht; rw [ite_eq_right (Ne.symm ht)]; change (-(0 : Int)) * _ = 0; omega
          rw [hneg]; simp only [matDiag, matSmul, matId, d2, d12]
          by_cases heq : (⟨i.val - n, by omega⟩ : Fin n) = ⟨j.val - n, by omega⟩
          · simp only [heq, ↓reduceIte]
            by_cases hp : (i.val - n) % 2 = 0
            · rw [ite_eq_left hp, ite_eq_left hp]; decide
            · rw [ite_eq_right hp, ite_eq_right hp]; decide
          · simp only [heq, ↓reduceIte]; rfl
      · rw [CRing.add_zero]
        by_cases hi1 : i.val < n <;> simp only [hi1, ↓reduceDIte]
        · exact CRing.add_zero _
        · have hneg : matMul (matNeg (matId n)) U ⟨i.val - n, by omega⟩ ⟨j.val - (n + n), by omega⟩ =
                      -(U ⟨i.val - n, by omega⟩ ⟨j.val - (n + n), by omega⟩) := by
            simp only [matMul, matNeg, matId]
            rw [finSum_single ⟨i.val - n, by omega⟩]
            · rw [ite_eq_left rfl]; change (-1 : Int) * _ = _; omega
            · intro t ht; rw [ite_eq_right (Ne.symm ht)]; change (-(0 : Int)) * _ = 0; omega
          rw [hneg]; simp only [matNeg, matSmul]
          change -(U ⟨i.val - n, by omega⟩ ⟨j.val - (n + n), by omega⟩) +
                 -(U ⟨i.val - n, by omega⟩ ⟨j.val - (n + n), by omega⟩) =
                 (-2 : Int) * U ⟨i.val - n, by omega⟩ ⟨j.val - (n + n), by omega⟩
          omega
      · by_cases hj1 : j.val < n <;> simp only [hj1, ↓reduceDIte]
        · rw [CRing.add_zero]; exact CRing.neg_add_cancel _
        · rw [CRing.add_zero]
          have hneg : matMul (matNeg (matTrans U)) (matDiag d2) ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩ =
                      CRing.neg (matMul (matTrans U) (matDiag d2) ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩) := by
            simp only [matMul, matNeg]; rw [← finSum_neg]
            apply finSum_congr; intro t; exact CRing.neg_mul _ _
          rw [hneg, hUt_D2]; simp only [matSmul, matNeg]
          change -(2 * matTrans U ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩) +
                 -(matTrans U ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩) =
                 (-3 : Int) * matTrans U ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩
          omega
      · have hneg : matMul (matNeg (matTrans U)) U ⟨i.val - (n + n), by omega⟩ ⟨j.val - (n + n), by omega⟩ =
                    CRing.neg (matMul (matTrans U) U ⟨i.val - (n + n), by omega⟩ ⟨j.val - (n + n), by omega⟩) := by
          simp only [matMul, matNeg]; rw [← finSum_neg]
          apply finSum_congr; intro t; exact CRing.neg_mul _ _
        rw [hneg, hUtU, CRing.add_zero]; exact CRing.neg_add_cancel _
    let M2 : Mat Int ((n + n) + c) ((n + n) + c) :=
      blockMat (blockMat (matId n) (matDiag d2) (matZero n n) (matSmul (-2 : Int) (matId n)))
               (vBlock U (matSmul (-2 : Int) U))
               (matZero c (n + n))
               (matSmul (6 : Int) (matId c))
    have hE2M1 : matMul E2 M1 = M2 := by
      dsimp only [E2, M1, M2]
      rw [blockMat_mul, matMul_zero_left, matMul_zero_left,
          hBlock_mul_blockMat, hBlock_mul_vBlock, mul_hBlock,
          matMul_zero_left, matMul_zero_left, matMul_zero_left,
          matMul_zero_right, matMul_zero_right, matMul_zero_right,
          matMul_id_left, matMul_id_left]
      funext i j
      simp only [blockMat, vBlock, hBlock, matAdd, matZero]
      by_cases hi2 : i.val < n + n <;> by_cases hj2 : j.val < n + n <;> simp only [hi2, hj2, ↓reduceDIte]
      · exact CRing.add_zero _
      · exact CRing.add_zero _
      · by_cases hj1 : j.val < n <;> simp only [hj1, ↓reduceDIte]
        · exact CRing.add_zero _
        · rw [CRing.zero_add]
          have h1 : matMul (matSmul (-3 : Int) (matTrans U)) (matSmul (-2 : Int) (matId n))
                      ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩ =
                    6 * matTrans U ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩ := by
            simp only [matMul, matSmul, matId]
            rw [finSum_single ⟨j.val - n, by omega⟩]
            · rw [ite_eq_left rfl]; change (-3 * matTrans U _ _) * (-2 * 1) = _; omega
            · intro t ht; rw [ite_eq_right ht]; change (-3 * matTrans U _ _) * (-2 * 0) = 0; omega
          have h2 : matMul (matSmul (2 : Int) (matId c)) (matSmul (-3 : Int) (matTrans U))
                      ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩ =
                    (-6) * matTrans U ⟨i.val - (n + n), by omega⟩ ⟨j.val - n, by omega⟩ := by
            simp only [matMul, matSmul, matId]
            rw [finSum_single ⟨i.val - (n + n), by omega⟩]
            · rw [ite_eq_left rfl]; change (2 * 1 : Int) * (-3 * matTrans U _ _) = _; omega
            · intro t ht; rw [ite_eq_right (Ne.symm ht)]; change (2 * 0 : Int) * _ = 0; omega
          change matMul (matSmul (-3 : Int) (matTrans U)) (matSmul (-2 : Int) (matId n)) _ _ +
                 matMul (matSmul (2 : Int) (matId c)) (matSmul (-3 : Int) (matTrans U)) _ _ = 0
          rw [h1, h2]; omega
      · rw [CRing.zero_add, CRing.add_zero]
        have h1 : matMul (matSmul (-3 : Int) (matTrans U)) (matSmul (-2 : Int) U)
                    ⟨i.val - (n + n), by omega⟩ ⟨j.val - (n + n), by omega⟩ =
                  6 * matMul (matTrans U) U ⟨i.val - (n + n), by omega⟩ ⟨j.val - (n + n), by omega⟩ := by
          simp only [matMul, matSmul]
          have hterm : ∀ t : Fin n,
              CRing.mul (CRing.mul (-3 : Int) (matTrans U ⟨i.val - (n + n), by omega⟩ t))
                        (CRing.mul (-2 : Int) (U t ⟨j.val - (n + n), by omega⟩)) =
              CRing.mul (6 : Int) (CRing.mul (matTrans U ⟨i.val - (n + n), by omega⟩ t)
                                             (U t ⟨j.val - (n + n), by omega⟩)) := by
            intro t
            change (-3 * matTrans U _ t) * (-2 * U t _) = 6 * (matTrans U _ t * U t _)
            rw [Int.mul_assoc (-3), Int.mul_left_comm (matTrans U _ t) (-2), ← Int.mul_assoc (-3) (-2)]; rfl
          rw [finSum_congr hterm, ← finSum_mul_left]; rfl
        rw [h1, hUtU]; rfl
    have hdet_prod : (2 : Int) ^ c * det P6 = (-2 : Int) ^ n * (6 : Int) ^ c := by
      have hm1 := det_mul E1 P6
      rw [hdetE1, CRing.one_mul, hE1P6] at hm1
      have hm2 := det_mul E2 M1
      rw [hdetE2, hE2M1] at hm2
      have hdetM2 : det M2 = (-2 : Int) ^ n * (6 : Int) ^ c := by
        dsimp only [M2]
        rw [det_blockUpper, det_blockUpper, det_id, CRing.one_mul, det_smul_id, det_smul_id,
            CRing.pow_int, CRing.pow_int]; rfl
      change CRing.mul ((2 : Int) ^ c) (det P6) = _
      rw [← hm1, ← hm2, hdetM2]
    intro hz
    rw [hz, Int.mul_zero] at hdet_prod
    have hne : (-2 : Int) ^ n * (6 : Int) ^ c ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with ha | hb
      · exact int_pow_ne_zero (-2) (by decide) n ha
      · exact int_pow_ne_zero 6 (by decide) c hb
    exact hne hdet_prod.symm
  -- Step 4: `P6 * L6 = D6 * P6` via our 9 sub-block identities!
  have hPL : matMul P6 L6 = matMul D6 P6 := by
    dsimp only [P6, L6, D6]
    simp only [blockMat_mul, blockMat_mul_vBlock, hBlock_mul_blockMat,
               hBlock_mul_vBlock, vBlock_mul, matMul_zero_left, matMul_zero_right,
               matMul_id_left, matMul_id_right, mul_hBlock]
    funext i j
    simp only [blockMat, vBlock, hBlock, matAdd, matZero]
    by_cases hi2 : i.val < n + n <;> by_cases hj2 : j.val < n + n <;> simp only [hi2, hj2, ↓reduceDIte]
    · -- Top-left `(n + n) × (n + n)` block (sub-blocks `(1,1), (1,2), (2,1), (2,2)`)
      by_cases hi1 : i.val < n <;> by_cases hj1 : j.val < n <;> simp only [hi1, hj1, ↓reduceDIte]
      · -- Sub-block (1, 1): `A + D2 * C + 0 = T3 + 0 + 0`
        rw [CRing.add_zero, CRing.add_zero, CRing.add_zero, matDiag_mul]
        simp only [A, C, T3, tridiagMat, d2]
        by_cases heq : i.val = j.val
        · have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
          rw [ite_eq_left heq, ite_eq_left heq, ite_eq_right hnotC]
          change (4 : Int) + _ * 0 = 4; omega
        · rw [ite_eq_right heq, ite_eq_right heq]
          by_cases h1 : i.val + 1 = j.val
          · rw [ite_eq_left h1, ite_eq_left h1]
            by_cases hp : i.val % 2 = 0
            · have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
              rw [ite_eq_left hp, ite_eq_right hnotC, ite_eq_left hp]; decide
            · have hyesC : i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := ⟨by omega, Or.inl h1⟩
              rw [ite_eq_right hp, ite_eq_left hyesC, ite_eq_right hp]; decide
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : j.val + 1 = i.val
            · rw [ite_eq_left h2, ite_eq_left h2]
              by_cases hp : i.val % 2 = 0
              · have hpj : ¬ (j.val % 2 = 0) := by omega
                have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
                rw [ite_eq_left hp, ite_eq_right hnotC, ite_eq_right hpj]; decide
              · have hpj : j.val % 2 = 0 := by omega
                have hyesC : i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := ⟨by omega, Or.inr h2⟩
                rw [ite_eq_right hp, ite_eq_left hyesC, ite_eq_left hpj]; decide
            · have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by omega
              rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hnotC]
              change (0 : Int) + _ * 0 = 0; omega
      · -- Sub-block (1, 2): `B + D2 * A + U * W^T = T3 * D2 + 0 + 0`
        rw [CRing.add_zero, CRing.add_zero, hU_Wt, matDiag_mul, matMul_diag]
        let jj : Fin n := ⟨j.val - n, by omega⟩
        change B ⟨i.val, hi1⟩ jj + d2 ⟨i.val, hi1⟩ * A ⟨i.val, hi1⟩ jj + C ⟨i.val, hi1⟩ jj =
               T3 ⟨i.val, hi1⟩ jj * d2 jj
        simp only [A, B, C, T3, tridiagMat, d2]
        by_cases heq : i.val = jj.val
        · have hnotB : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
          have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
          rw [ite_eq_right hnotB, ite_eq_right hnotC, ite_eq_left heq, ite_eq_left heq]
          by_cases hp : i.val % 2 = 0
          · have hpj : jj.val % 2 = 0 := by omega
            rw [ite_eq_left hp, ite_eq_left hpj]; decide
          · have hpj : ¬ (jj.val % 2 = 0) := by omega
            rw [ite_eq_right hp, ite_eq_right hpj]; decide
        · rw [ite_eq_right heq, ite_eq_right heq]
          by_cases h1 : i.val + 1 = jj.val
          · rw [ite_eq_left h1, ite_eq_left h1]
            by_cases hp : i.val % 2 = 0
            · have hpj : ¬ (jj.val % 2 = 0) := by omega
              have hyesB : i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val) := ⟨hp, Or.inl h1⟩
              have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
              rw [ite_eq_left hyesB, ite_eq_right hnotC, ite_eq_left hp, ite_eq_left hp, ite_eq_right hpj]; decide
            · have hpj : jj.val % 2 = 0 := by omega
              have hnotB : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
              have hyesC : i.val % 2 = 1 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val) := ⟨by omega, Or.inl h1⟩
              rw [ite_eq_right hnotB, ite_eq_left hyesC, ite_eq_right hp, ite_eq_right hp, ite_eq_left hpj]; decide
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : jj.val + 1 = i.val
            · rw [ite_eq_left h2, ite_eq_left h2]
              by_cases hp : i.val % 2 = 0
              · have hpj : ¬ (jj.val % 2 = 0) := by omega
                have hyesB : i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val) := ⟨hp, Or.inr h2⟩
                have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
                rw [ite_eq_left hyesB, ite_eq_right hnotC, ite_eq_left hp, ite_eq_right hpj, ite_eq_right hpj]; decide
              · have hpj : jj.val % 2 = 0 := by omega
                have hnotB : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
                have hyesC : i.val % 2 = 1 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val) := ⟨by omega, Or.inr h2⟩
                rw [ite_eq_right hnotB, ite_eq_left hyesC, ite_eq_right hp, ite_eq_left hpj, ite_eq_left hpj]; decide
            · have hnotB : ¬ (i.val % 2 = 0 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
              have hnotC : ¬ (i.val % 2 = 1 ∧ (i.val + 1 = jj.val ∨ jj.val + 1 = i.val)) := by omega
              rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hnotB, ite_eq_right hnotC]
              change (0 : Int) + _ * 0 + 0 = 0 * _; omega
      · -- Sub-block (2, 1): `A + D12 * C + 0 = 0 + A + 0`
        rw [CRing.add_zero, CRing.add_zero, CRing.zero_add, matDiag_mul]
        let ii : Fin n := ⟨i.val - n, by omega⟩
        change A ii ⟨j.val, hj1⟩ + d12 ii * C ii ⟨j.val, hj1⟩ = A ii ⟨j.val, hj1⟩
        have hz : d12 ii * C ii ⟨j.val, hj1⟩ = 0 := by
          simp only [d12, C]
          by_cases hp : ii.val % 2 = 0
          · have hnotC : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = j.val ∨ j.val + 1 = ii.val)) := by omega
            rw [ite_eq_left hp, ite_eq_right hnotC]; decide
          · rw [ite_eq_right hp]; exact Int.zero_mul _
        rw [hz, Int.add_zero]
      · -- Sub-block (2, 2): `B + D12 * A + (-U) * W^T = 0 + A * D12 + 0`
        rw [CRing.add_zero, CRing.zero_add, matDiag_mul, matMul_diag]
        let ii : Fin n := ⟨i.val - n, by omega⟩
        let jj : Fin n := ⟨j.val - n, by omega⟩
        have hnegUW : matMul (matNeg U) (matTrans W) ii jj = -(C ii jj) := by
          have h1 : matMul (matNeg U) (matTrans W) ii jj = CRing.neg (matMul U (matTrans W) ii jj) := by
            simp only [matMul, matNeg]; rw [← finSum_neg]; apply finSum_congr; intro s; exact CRing.neg_mul _ _
          rw [h1, hU_Wt]; rfl
        change B ii jj + d12 ii * A ii jj + matMul (matNeg U) (matTrans W) ii jj = A ii jj * d12 jj
        rw [hnegUW]
        simp only [A, B, C, tridiagMat, d12]
        by_cases heq : ii.val = jj.val
        · have hnotB : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
          have hnotC : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
          rw [ite_eq_right hnotB, ite_eq_right hnotC, ite_eq_left heq]
          by_cases hp : ii.val % 2 = 0
          · have hpj : jj.val % 2 = 0 := by omega
            rw [ite_eq_left hp, ite_eq_left hpj]; decide
          · have hpj : ¬ (jj.val % 2 = 0) := by omega
            rw [ite_eq_right hp, ite_eq_right hpj]; decide
        · rw [ite_eq_right heq]
          by_cases h1 : ii.val + 1 = jj.val
          · rw [ite_eq_left h1]
            by_cases hp : ii.val % 2 = 0
            · have hpj : ¬ (jj.val % 2 = 0) := by omega
              have hyesB : ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val) := ⟨hp, Or.inl h1⟩
              have hnotC : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
              rw [ite_eq_left hyesB, ite_eq_right hnotC, ite_eq_left hp, ite_eq_right hpj]; decide
            · have hpj : jj.val % 2 = 0 := by omega
              have hnotB : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
              have hyesC : ii.val % 2 = 1 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val) := ⟨by omega, Or.inl h1⟩
              rw [ite_eq_right hnotB, ite_eq_left hyesC, ite_eq_right hp, ite_eq_left hpj]; decide
          · rw [ite_eq_right h1]
            by_cases h2 : jj.val + 1 = ii.val
            · rw [ite_eq_left h2]
              by_cases hp : ii.val % 2 = 0
              · have hpj : ¬ (jj.val % 2 = 0) := by omega
                have hyesB : ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val) := ⟨hp, Or.inr h2⟩
                have hnotC : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
                rw [ite_eq_left hyesB, ite_eq_right hnotC, ite_eq_left hp, ite_eq_right hpj]; decide
              · have hpj : jj.val % 2 = 0 := by omega
                have hnotB : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
                have hyesC : ii.val % 2 = 1 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val) := ⟨by omega, Or.inr h2⟩
                rw [ite_eq_right hnotB, ite_eq_left hyesC, ite_eq_right hp, ite_eq_left hpj]; decide
            · have hnotB : ¬ (ii.val % 2 = 0 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
              have hnotC : ¬ (ii.val % 2 = 1 ∧ (ii.val + 1 = jj.val ∨ jj.val + 1 = ii.val)) := by omega
              rw [ite_eq_right h2, ite_eq_right hnotB, ite_eq_right hnotC]
              change (0 : Int) + _ * 0 + -0 = 0 * _; omega
    · -- Top-right `(n + n) × c` block (sub-blocks `(1,3), (2,3)`)
      rw [CRing.add_zero]
      let s : Fin c := ⟨j.val - (n + n), by omega⟩
      by_cases hi1 : i.val < n <;> simp only [hi1, ↓reduceDIte]
      · -- Sub-block (1, 3): `D2 * W + U * 4I = T3 * U`
        rw [CRing.zero_add, CRing.add_zero, matDiag_mul]
        have hU4 : matMul U (matSmul (4 : Int) (matId c)) ⟨i.val, hi1⟩ s = 4 * U ⟨i.val, hi1⟩ s := by
          simp only [matMul, matSmul, matId]
          rw [finSum_single s]
          · rw [ite_eq_left rfl]; change U ⟨i.val, hi1⟩ s * (4 * 1) = _; omega
          · intro t ht; rw [ite_eq_right ht]; change U ⟨i.val, hi1⟩ t * (4 * 0) = 0; omega
        have hT3U : matMul T3 U ⟨i.val, hi1⟩ s = T3 ⟨i.val, hi1⟩ ⟨2 * s.val + 1, by have := s.isLt; omega⟩ := by
          simp only [matMul, U, matU4]
          have hs_lt : 2 * s.val + 1 < n := by have := s.isLt; omega
          rw [finSum_single ⟨2 * s.val + 1, hs_lt⟩]
          · dsimp only; rw [ite_eq_left rfl]; exact Int.mul_one _
          · intro t ht; have hne : t.val ≠ 2 * s.val + 1 := fun h => ht (Fin.ext h)
            rw [ite_eq_right hne]; exact Int.mul_zero _
        change d2 ⟨i.val, hi1⟩ * W ⟨i.val, hi1⟩ s + matMul U (matSmul (4 : Int) (matId c)) ⟨i.val, hi1⟩ s =
               matMul T3 U ⟨i.val, hi1⟩ s
        rw [hU4, hT3U]
        simp only [d2, W, U, matU4, T3, tridiagMat]
        by_cases heq : i.val = 2 * s.val + 1
        · have hnotW : ¬ (i.val = 2 * s.val ∨ i.val = 2 * s.val + 2) := by omega
          have hodd : ¬ (i.val % 2 = 0) := by omega
          rw [ite_eq_right hodd, ite_eq_right hnotW, ite_eq_left heq, ite_eq_left heq]; decide
        · rw [ite_eq_right heq, ite_eq_right heq]
          by_cases h1 : i.val = 2 * s.val
          · have hev : i.val % 2 = 0 := by omega
            have hW1 : i.val = 2 * s.val ∨ i.val = 2 * s.val + 2 := Or.inl h1
            have ha : i.val + 1 = 2 * s.val + 1 := by omega
            rw [ite_eq_left hev, ite_eq_left hW1, ite_eq_left ha, ite_eq_left hev]; decide
          · by_cases h2 : i.val = 2 * s.val + 2
            · have hev : i.val % 2 = 0 := by omega
              have hW2 : i.val = 2 * s.val ∨ i.val = 2 * s.val + 2 := Or.inr h2
              have ha : ¬ (i.val + 1 = 2 * s.val + 1) := by omega
              have hb : 2 * s.val + 1 + 1 = i.val := by omega
              have hodd2 : ¬ ((2 * s.val + 1) % 2 = 0) := by omega
              rw [ite_eq_left hev, ite_eq_left hW2, ite_eq_right ha, ite_eq_left hb, ite_eq_right hodd2]; decide
            · have hnotW : ¬ (i.val = 2 * s.val ∨ i.val = 2 * s.val + 2) := by omega
              have ha : ¬ (i.val + 1 = 2 * s.val + 1) := by omega
              have hb : ¬ (2 * s.val + 1 + 1 = i.val) := by omega
              rw [ite_eq_right hnotW, ite_eq_right ha, ite_eq_right hb]
              change _ * 0 + 4 * 0 = 0; omega
      · -- Sub-block (2, 3): `D12 * W + (-U) * 4I = A * (-U)`
        rw [CRing.zero_add, CRing.zero_add, matDiag_mul]
        let ii : Fin n := ⟨i.val - n, by omega⟩
        have hU4 : matMul (matNeg U) (matSmul (4 : Int) (matId c)) ii s = (-4) * U ii s := by
          simp only [matMul, matNeg, matSmul, matId]
          rw [finSum_single s]
          · rw [ite_eq_left rfl]; change (-(U ii s)) * (4 * 1) = _; omega
          · intro t ht; rw [ite_eq_right ht]; change (-(U ii t)) * (4 * 0) = 0; omega
        have hAU : matMul A (matNeg U) ii s = -(A ii ⟨2 * s.val + 1, by have := s.isLt; omega⟩) := by
          simp only [matMul, matNeg, U, matU4]
          have hs_lt : 2 * s.val + 1 < n := by have := s.isLt; omega
          rw [finSum_single ⟨2 * s.val + 1, hs_lt⟩]
          · dsimp only; rw [ite_eq_left rfl]; change A ii _ * (-1 : Int) = _; omega
          · intro t ht; have hne : t.val ≠ 2 * s.val + 1 := fun h => ht (Fin.ext h)
            rw [ite_eq_right hne]; change A ii t * (-(0 : Int)) = 0; omega
        change d12 ii * W ii s + matMul (matNeg U) (matSmul (4 : Int) (matId c)) ii s =
               matMul A (matNeg U) ii s
        rw [hU4, hAU]
        simp only [d12, W, U, matU4, A, tridiagMat]
        by_cases heq : ii.val = 2 * s.val + 1
        · have hnotW : ¬ (ii.val = 2 * s.val ∨ ii.val = 2 * s.val + 2) := by omega
          have hodd : ¬ (ii.val % 2 = 0) := by omega
          rw [ite_eq_right hodd, ite_eq_right hnotW, ite_eq_left heq, ite_eq_left heq]; decide
        · rw [ite_eq_right heq, ite_eq_right heq]
          by_cases h1 : ii.val = 2 * s.val
          · have hev : ii.val % 2 = 0 := by omega
            have hW1 : ii.val = 2 * s.val ∨ ii.val = 2 * s.val + 2 := Or.inl h1
            have ha : ii.val + 1 = 2 * s.val + 1 := by omega
            rw [ite_eq_left hev, ite_eq_left hW1, ite_eq_left ha]; decide
          · by_cases h2 : ii.val = 2 * s.val + 2
            · have hev : ii.val % 2 = 0 := by omega
              have hW2 : ii.val = 2 * s.val ∨ ii.val = 2 * s.val + 2 := Or.inr h2
              have ha : ¬ (ii.val + 1 = 2 * s.val + 1) := by omega
              have hb : 2 * s.val + 1 + 1 = ii.val := by omega
              rw [ite_eq_left hev, ite_eq_left hW2, ite_eq_right ha, ite_eq_left hb]; decide
            · have hnotW : ¬ (ii.val = 2 * s.val ∨ ii.val = 2 * s.val + 2) := by omega
              have ha : ¬ (ii.val + 1 = 2 * s.val + 1) := by omega
              have hb : ¬ (2 * s.val + 1 + 1 = ii.val) := by omega
              rw [ite_eq_right hnotW, ite_eq_right ha, ite_eq_right hb]
              change _ * 0 + (-4) * 0 = -0; omega
    · -- Bottom-left `c × (n + n)` block (sub-blocks `(3,1), (3,2)`)
      rw [CRing.zero_add]
      let s : Fin c := ⟨i.val - (n + n), by omega⟩
      by_cases hj1 : j.val < n <;> simp only [hj1, ↓reduceDIte]
      · -- Sub-block (3, 1): `U^T * A + (-U^T) * C = 4I * U^T`
        rw [CRing.add_zero]
        have hneg : matMul (matNeg (matTrans U)) C s ⟨j.val, hj1⟩ = CRing.neg (matMul (matTrans U) C s ⟨j.val, hj1⟩) := by
          simp only [matMul, matNeg]; rw [← finSum_neg]; apply finSum_congr; intro t; exact CRing.neg_mul _ _
        have h4 : matMul (matSmul (4 : Int) (matId c)) (matTrans U) s ⟨j.val, hj1⟩ =
                  4 * matTrans U s ⟨j.val, hj1⟩ := by
          simp only [matMul, matSmul, matId]
          rw [finSum_single s]
          · rw [ite_eq_left rfl]; change (4 * 1 : Int) * _ = _; omega
          · intro t ht; rw [ite_eq_right (Ne.symm ht)]; change (4 * 0 : Int) * _ = 0; omega
        change matMul (matTrans U) A s ⟨j.val, hj1⟩ + matMul (matNeg (matTrans U)) C s ⟨j.val, hj1⟩ =
               matMul (matSmul (4 : Int) (matId c)) (matTrans U) s ⟨j.val, hj1⟩
        rw [hUt_A, hneg, hUt_C, h4]
        simp only [matAdd, matSmul]
        change 4 * matTrans U s ⟨j.val, hj1⟩ + matTrans W s ⟨j.val, hj1⟩ + -(matTrans W s ⟨j.val, hj1⟩) =
               4 * matTrans U s ⟨j.val, hj1⟩
        omega
      · -- Sub-block (3, 2): `U^T * B + (-U^T) * A + W^T = 4I * (-U^T)`
        let jj : Fin n := ⟨j.val - n, by omega⟩
        have hneg : matMul (matNeg (matTrans U)) A s jj = CRing.neg (matMul (matTrans U) A s jj) := by
          simp only [matMul, matNeg]; rw [← finSum_neg]; apply finSum_congr; intro t; exact CRing.neg_mul _ _
        have h4 : matMul (matSmul (4 : Int) (matId c)) (matNeg (matTrans U)) s jj =
                  -(4 * matTrans U s jj) := by
          simp only [matMul, matSmul, matId, matNeg]
          rw [finSum_single s]
          · rw [ite_eq_left rfl]; change (4 * 1 : Int) * -(matTrans U s jj) = _; omega
          · intro t ht; rw [ite_eq_right (Ne.symm ht)]; change (4 * 0 : Int) * _ = 0; omega
        change matMul (matTrans U) B s jj + matMul (matNeg (matTrans U)) A s jj + matTrans W s jj =
               matMul (matSmul (4 : Int) (matId c)) (matNeg (matTrans U)) s jj
        rw [hUt_B, hneg, hUt_A, h4]
        simp only [matZero, matAdd, matSmul]
        change 0 + -(4 * matTrans U s jj + matTrans W s jj) + matTrans W s jj = -(4 * matTrans U s jj)
        omega
    · -- Bottom-right `c × c` block (sub-block `(3,3)`): `(-U^T) * W + 4I = 4I`
      rw [CRing.zero_add, CRing.zero_add]
      let s : Fin c := ⟨i.val - (n + n), by omega⟩
      let t : Fin c := ⟨j.val - (n + n), by omega⟩
      have hneg : matMul (matNeg (matTrans U)) W s t = CRing.neg (matMul (matTrans U) W s t) := by
        simp only [matMul, matNeg]; rw [← finSum_neg]; apply finSum_congr; intro x; exact CRing.neg_mul _ _
      change matMul (matNeg (matTrans U)) W s t + matSmul (4 : Int) (matId c) s t =
             matSmul (4 : Int) (matId c) s t
      rw [hneg, hUt_W]; simp only [matZero]; change (-(0 : Int)) + _ = _; omega
  -- Step 5: Take determinants and cancel `det P6 ≠ 0`!
  rw [hL6]
  have hdet_eq : det P6 * det L6 = det P6 * det D6 := by
    have h := congrArg det hPL
    rw [det_mul, det_mul, CRing.mul_comm (det D6) (det P6)] at h; exact h
  have hdetL : det L6 = det D6 := Int.eq_of_mul_eq_mul_left hdetP6_ne hdet_eq
  rw [hdetL]
  dsimp only [D6]
  rw [det_blockUpper, det_blockUpper, det_smul_id, CRing.pow_int]
  have hprod3 : ∀ i : Nat, CRing.mul (if i % 2 = 0 then (-1 : Int) else -3)
                                     (if i % 2 = 0 then (-3 : Int) else -1) = 3 := by
    intro i; by_cases hp : i % 2 = 0
    · rw [ite_eq_left hp, ite_eq_left hp]; decide
    · rw [ite_eq_right hp, ite_eq_right hp]; decide
  have hsub : n + 1 = k := by omega
  rw [det_tridiag (R := Int) 4 3 _ _ hprod3 n,
      det_tridiag (R := Int) 4 1 (fun _ => -1) (fun _ => -1) (fun _ => rfl) n, hsub]; rfl

/-- Closed form for row `m = 6`:
    `T(6, k) = 64 ^ (k - 1) * (tridiagSeq 4 3 k * tridiagSeq 4 1 k)`. -/
theorem T_six_closed (k : Nat) (hk : 1 ≤ k) :
    (T 6 k : Int) = (64 : Int) ^ (k - 1) * (tridiagSeq (4 : Int) 3 k * tridiagSeq (4 : Int) 1 k) := by
  rw [T_master 6 k (by omega) hk, det_oddInt_six k hk]
  have hexp : evenIntCount 6 k + (k - 1) / 2 = 3 * (k - 1) := by unfold evenIntCount; omega
  have hpow : (4 : Int) ^ (evenIntCount 6 k) * (4 : Int) ^ ((k - 1) / 2) = (64 : Int) ^ (k - 1) := by
    rw [← Int.pow_add, hexp]
    have h64 : ∀ r : Nat, (4 : Int) ^ (3 * r) = (64 : Int) ^ r := by
      intro r; induction r with
      | zero => rfl
      | succ s ih =>
        have h3 : 3 * (s + 1) = 3 * s + 1 + 1 + 1 := by omega
        rw [h3, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih,
            Int.mul_assoc, Int.mul_assoc]; rfl
    exact h64 (k - 1)
  rw [Int.mul_comm (tridiagSeq (4 : Int) 3 k * tridiagSeq (4 : Int) 1 k), ← Int.mul_assoc, hpow]

/-- **Conjecture 5 (OEIS A400778)**:
    `T(6, k) = 1024 * T(6, k - 1) - 237568 * T(6, k - 2) + 12582912 * T(6, k - 3) - 150994944 * T(6, k - 4)`
    for all `k ≥ 5` (hence for all `k ≥ 6`). -/
theorem T_six_rec (k : Nat) (hk : 5 ≤ k) :
    (T 6 k : Int) =
    1024 * (T 6 (k - 1) : Int) - 237568 * (T 6 (k - 2) : Int) +
    12582912 * (T 6 (k - 3) : Int) - 150994944 * (T 6 (k - 4) : Int) := by
  let w : Nat → Int := fun r => tridiagSeq (4 : Int) 3 r * tridiagSeq (4 : Int) 1 r
  have hw_rec : w k = 16 * w (k - 1) - 58 * w (k - 2) + 48 * w (k - 3) - 9 * w (k - 4) := by
    let m := k - 4
    have hm0 : m = k - 4 := rfl
    have hm1 : m + 1 = k - 3 := by omega
    have hm2 : m + 2 = k - 2 := by omega
    have hm3 : m + 3 = k - 1 := by omega
    have hm4 : m + 4 = k := by omega
    have hrec := tridiagSeq_hadamard_rec (R := Int) 3 1 m
    dsimp only at hrec
    have hc4 : CRing.ofInt (R := Int) 4 = 4 := CRing.ofInt_int 4
    have hc16 : CRing.ofInt (R := Int) 16 = 16 := CRing.ofInt_int 16
    have hc2 : CRing.ofInt (R := Int) 2 = 2 := CRing.ofInt_int 2
    rw [hc4, hc16, hc2, hm4, hm3, hm2, hm1, hm0] at hrec
    change w k + (58 * w (k - 2) + 9 * w (k - 4)) = 16 * w (k - 1) + 48 * w (k - 3) at hrec
    omega
  rw [T_six_closed k (by omega), T_six_closed (k - 1) (by omega), T_six_closed (k - 2) (by omega),
      T_six_closed (k - 3) (by omega), T_six_closed (k - 4) (by omega)]
  have h1 : k - 1 - 1 = k - 2 := by omega
  have h2 : k - 2 - 1 = k - 3 := by omega
  have h3 : k - 3 - 1 = k - 4 := by omega
  have h4 : k - 4 - 1 = k - 5 := by omega
  rw [h1, h2, h3, h4]
  change (64 : Int) ^ (k - 1) * w k =
         1024 * ((64 : Int) ^ (k - 2) * w (k - 1)) -
         237568 * ((64 : Int) ^ (k - 3) * w (k - 2)) +
         12582912 * ((64 : Int) ^ (k - 4) * w (k - 3)) -
         150994944 * ((64 : Int) ^ (k - 5) * w (k - 4))
  rw [hw_rec]
  let P : Int := (64 : Int) ^ (k - 5)
  have hp4 : (64 : Int) ^ (k - 4) = 64 * P := by
    have h : k - 4 = (k - 5) + 1 := by omega
    rw [h, Int.pow_succ, Int.mul_comm]
  have hp3 : (64 : Int) ^ (k - 3) = 4096 * P := by
    have h : k - 3 = (k - 4) + 1 := by omega
    have hn : (64 : Int) * 64 = 4096 := by decide
    rw [h, Int.pow_succ, hp4, Int.mul_comm _ 64, ← Int.mul_assoc, hn]
  have hp2 : (64 : Int) ^ (k - 2) = 262144 * P := by
    have h : k - 2 = (k - 3) + 1 := by omega
    have hn : (64 : Int) * 4096 = 262144 := by decide
    rw [h, Int.pow_succ, hp3, Int.mul_comm _ 64, ← Int.mul_assoc, hn]
  have hp1 : (64 : Int) ^ (k - 1) = 16777216 * P := by
    have h : k - 1 = (k - 2) + 1 := by omega
    have hn : (64 : Int) * 262144 = 16777216 := by decide
    rw [h, Int.pow_succ, hp2, Int.mul_comm _ 64, ← Int.mul_assoc, hn]
  rw [hp1, hp2, hp3, hp4]
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
  have t1 : 16777216 * P * (16 * w (k - 1)) = 1024 * (262144 * P * w (k - 1)) := by
    have hn : (16777216 : Int) * 16 = 1024 * 262144 := by decide
    rw [Int.mul_assoc 16777216, Int.mul_left_comm P 16, ← Int.mul_assoc 16777216 16,
        ← Int.mul_assoc 1024, ← Int.mul_assoc 1024 262144, hn, ← Int.mul_assoc]
  have t2 : 16777216 * P * (58 * w (k - 2)) = 237568 * (4096 * P * w (k - 2)) := by
    have hn : (16777216 : Int) * 58 = 237568 * 4096 := by decide
    rw [Int.mul_assoc 16777216, Int.mul_left_comm P 58, ← Int.mul_assoc 16777216 58,
        ← Int.mul_assoc 237568, ← Int.mul_assoc 237568 4096, hn, ← Int.mul_assoc]
  have t3 : 16777216 * P * (48 * w (k - 3)) = 12582912 * (64 * P * w (k - 3)) := by
    have hn : (16777216 : Int) * 48 = 12582912 * 64 := by decide
    rw [Int.mul_assoc 16777216, Int.mul_left_comm P 48, ← Int.mul_assoc 16777216 48,
        ← Int.mul_assoc 12582912, ← Int.mul_assoc 12582912 64, hn, ← Int.mul_assoc]
  have t4 : 16777216 * P * (9 * w (k - 4)) = 150994944 * (P * w (k - 4)) := by
    have hn : (16777216 : Int) * 9 = 150994944 := by decide
    rw [Int.mul_assoc 16777216, Int.mul_left_comm P 9, ← Int.mul_assoc 16777216 9, hn]
  rw [t1, t2, t3, t4]

end A400778
