import DefectOne

namespace VincularFrontier

theorem startRows_exact_support (b : List Nat) (v : PositiveBlocks b)
    (j : Nat) (hj : j≤b.sum) (p : Nat) :
    p∈startRows b j ↔ p≤prefMax b j := by
  refine ⟨startRows_max b j hj p,?_⟩
  induction b generalizing j p with
  | nil =>
    have z : j=0 := by simpa using hj
    subst j
    simp [startRows,prefMax,cutAt]
  | cons a t ih =>
    by_cases e : j<a
    · rw [startRows_partial a t j e,List.mem_reverse,List.mem_range,prefMax,ite_eq_right (show ¬a≤j by omega)]
      omega
    · have aj : a≤j := by omega
      have ax := v a List.mem_cons_self
      have tailV : PositiveBlocks t := fun x hx=>v x (List.mem_cons_of_mem _ hx)
      have bound : j-a≤t.sum := by change j≤a+t.sum at hj; omega
      rw [startRows_complete a t j aj,List.mem_append,prefMax,ite_eq_left aj]
      intro h
      by_cases z : p=1+prefMax t (j-a)
      · exact Or.inl (List.mem_replicate.mpr ⟨by omega,z⟩)
      · exact Or.inr (ih tailV _ bound p (by omega))

def cutCumulative (U : List (Nat × Nat)) (p q : Nat) : Nat :=
  U.countP (fun x=>decide (p≤x.1 ∧ q≤x.2))

def rowCumulative (b : List Nat) (p q : Nat) : Nat := cutCumulative (rowCuts b) p q

def generalExtra (b : List Nat) (p q : Nat) : Nat :=
  ((List.range (b.sum+1)).map (fun j=>
    if (cutAt b j).2.length=q then (startRows b j).count p-1 else 0)).sum

theorem rowCumulative_as_sum (b : List Nat) (p q : Nat) :
    rowCumulative b p q=
      ((List.range (b.sum+1)).map (fun j=>
        if p≤prefMax b j ∧ q≤(cutAt b j).2.length then 1 else 0)).sum := by
  rw [rowCumulative,cutCumulative,rowCuts_offsets,List.countP_map]
  generalize List.range (b.sum+1)=L
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.countP_cons,List.map_cons,List.sum_cons,ih]
    simp only [Function.comp_apply,decide_eq_true_eq,Nat.add_comm]

theorem row_conservation_transfer (b : List Nat) (v : PositiveBlocks b)
    (p q : Nat) (hp : 0<p) (hq : 0<q) :
    ((compositionChildren b).flatMap rowCuts).count (p,q) +
      rowCumulative b p q + rowCumulative b (p-1) (q+1) =
      rowCumulative b p (q-1) + rowCumulative b (p-1) q + generalExtra b (p-1) q := by
  rw [(rowCuts_child_pool b).count_eq,List.count_append,(innerRows_by_later b).count_eq,
    outerRows,List.count_flatMap,List.count_flatMap,generalExtra]
  repeat rw [rowCumulative_as_sum]
  repeat rw [←sum_pointwise_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  let a := prefMax b j
  let r := (cutAt b j).2.length
  have jb : j≤b.sum := Nat.le_of_lt_succ (List.mem_range.mp hj)
  have out : (((List.range (a+1)).map (fun x=>(x,r+1))).count (p,q))=
    if p≤a ∧ r+1=q then 1 else 0 := by
    simp only [List.count_eq_countP,List.countP_map]
    by_cases e : r+1=q
    · have k : ((List.range (a+1)).countP (fun x=>(x,r+1)==(p,q)))=
        (List.range (a+1)).count p := by
        rw [List.count_eq_countP]
        apply List.countP_congr
        intro x _
        simp only [beq_iff_eq,Prod.mk.injEq,e,and_true]
      change ((List.range (a+1)).countP (fun x=>(x,r+1)==(p,q)))=_
      rw [k,List.Nodup.count List.nodup_range]
      simp [e,Nat.lt_succ_iff]
    · rw [List.countP_eq_zero.mpr (fun x _=>by simp [beq_iff_eq,Prod.mk.injEq,e])]
      simp [e]
  have inn : (((startRows b j).map (fun x=>(x+1,r))).count (p,q))=
    if r=q then (startRows b j).count (p-1) else 0 := by
    simp only [List.count_eq_countP,List.countP_map]
    by_cases e : r=q
    · rw [ite_eq_left e]
      apply List.countP_congr
      intro x _
      simp only [Function.comp_apply,beq_iff_eq,Prod.mk.injEq,e,and_true]
      omega
    · rw [ite_eq_right e,List.countP_eq_zero]
      intro x _
      simp [Function.comp_apply,beq_iff_eq,Prod.mk.injEq,e]
  change (((List.range (a+1)).map (fun x=>(x,r+1))).count (p,q)) +
    (((startRows b j).map (fun x=>(x+1,r))).count (p,q)) + _ + _ = _
  rw [out,inn]
  have supp := startRows_exact_support b v j jb (p-1)
  change (p-1)∈startRows b j ↔ p-1≤a at supp
  have pos : 0<(startRows b j).count (p-1) ↔ p-1≤a :=
    List.count_pos_iff.trans supp
  change (if p≤a ∧ r+1=q then 1 else 0) +
    (if r=q then (startRows b j).count (p-1) else 0) +
    (if p≤a ∧ q≤r then 1 else 0) +
    (if p-1≤a ∧ q+1≤r then 1 else 0) =
    (if p≤a ∧ q-1≤r then 1 else 0) +
    (if p-1≤a ∧ q≤r then 1 else 0) +
    (if r=q then (startRows b j).count (p-1)-1 else 0)
  by_cases rp : r=q
  · by_cases pa : p-1≤a
    · have hm := pos.mpr pa
      simp [rp,pa,show q-1≤q by omega,show ¬q+1≤q by omega]
      omega
    · have hz : (startRows b j).count (p-1)=0 := by
        have hzero := fun h=>pa (pos.mp h)
        omega
      have pb : ¬p≤a := by omega
      simp [rp,pa,pb,hz]
  · by_cases R : r<q
    · by_cases re : r+1=q
      · simp [rp,re,show ¬q≤r by omega,show ¬q+1≤r by omega,show q-1≤r by omega]
      · simp [rp,re,show ¬q≤r by omega,show ¬q+1≤r by omega,show ¬q-1≤r by omega]
    · simp [rp,show r+1≠q by omega,show q≤r by omega,show q+1≤r by omega,show q-1≤r by omega]


def seedCumulative (k n p q : Nat) : Nat := cutCumulative (wholeCuts (seedDesc k n)) p q
def seedExtra (k n p q : Nat) : Nat := ((seedDesc k n).map (fun b=>generalExtra b p q)).sum

theorem seedCumulative_sum (k n p q : Nat) :
    seedCumulative k n p q=((seedDesc k n).map (fun b=>rowCumulative b p q)).sum := by
  unfold seedCumulative cutCumulative wholeCuts rowCumulative rowCuts
  rw [List.countP_flatMap]
  rfl

theorem seed_conservation_transfer (k n p q : Nat) (hp : 0<p) (hq : 0<q) :
    seedMatrix k (n+1) p q + seedCumulative k n p q + seedCumulative k n (p-1) (q+1) =
      seedCumulative k n p (q-1) + seedCumulative k n (p-1) q + seedExtra k n (p-1) q := by
  repeat rw [seedCumulative_sum]
  unfold seedMatrix wholeCuts seedExtra
  rw [seedDesc,List.flatMap_assoc,List.count_flatMap]
  repeat rw [←sum_pointwise_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  exact row_conservation_transfer b (seedDesc_valid _ _ _ hb).1 p q hp hq

theorem cumulative_symm (L : List (Nat × Nat)) (P : L.Perm (L.map Prod.swap)) (p q : Nat) :
    cutCumulative L p q=cutCumulative L q p := by
  unfold cutCumulative
  have g := P.countP_eq (fun x=>decide (p≤x.1 ∧ q≤x.2))
  rw [g,List.countP_map]
  apply List.countP_congr
  rintro ⟨a,b⟩ hx
  simp only [Function.comp_apply,Prod.swap]
  simp only [decide_eq_true_eq]
  exact and_comm

theorem seed_symmetry_if_conservation
    (H : ∀ k n p q, 0<p → 0<q →
      seedCumulative k n (p-1) (q+1)=seedExtra k n (p-1) q+seedCumulative k n 0 (p+q))
    (k n : Nat) : (wholeCuts (seedDesc k n)).Perm ((wholeCuts (seedDesc k n)).map Prod.swap) := by
  induction n with
  | zero =>
    apply List.perm_iff_count.mpr
    intro ⟨p,q⟩
    have all (a b : Nat) :
        seedMatrix k 0 a b=if a+b=k then 1 else 0 := by
      by_cases e : a+b=k
      · rw [ite_eq_left e,seedMatrix,count_wholeCuts_on_boundary k 0 a b (by omega),
          diagonalSum_below k a b (by omega)]
      · rw [ite_eq_right e]
        by_cases d : a+b<k
        · exact seedMatrix_at_initial_lower _ _ _ d
        · exact seedMatrix_support _ _ _ _ (by omega)
    simp only [List.count_eq_countP,List.countP_map]
    have eq : ((wholeCuts (seedDesc k 0)).countP ((fun x=>x==(p,q)) ∘ Prod.swap)) =
        seedMatrix k 0 q p := by
      unfold seedMatrix
      rw [List.count_eq_countP]
      apply List.countP_congr
      rintro ⟨a,b⟩ _
      simp only [Function.comp_apply,Prod.swap,beq_iff_eq,Prod.mk.injEq]
      exact and_comm
    rw [eq]
    change seedMatrix k 0 p q=seedMatrix k 0 q p
    rw [all,all,Nat.add_comm p q]
  | succ n ih =>
    apply List.perm_iff_count.mpr
    intro ⟨p,q⟩
    have eq : (((wholeCuts (seedDesc k (n+1))).map Prod.swap).count (p,q)) =
        seedMatrix k (n+1) q p := by
      rw [seedMatrix,List.count_eq_countP,List.count_eq_countP,List.countP_map]
      apply List.countP_congr
      rintro ⟨a,b⟩ _
      simp only [Function.comp_apply,Prod.swap,beq_iff_eq,Prod.mk.injEq]
      exact and_comm
    rw [eq]
    change seedMatrix k (n+1) p q=seedMatrix k (n+1) q p
    by_cases ep : p=0
    · subst p
      exact seedMatrix_axes _ _ _
    · by_cases eq : q=0
      · subst q
        exact (seedMatrix_axes _ _ _).symm
      · have pp : 0<p := by omega
        have qq : 0<q := by omega
        have A := seed_conservation_transfer k n p q pp qq
        have B := seed_conservation_transfer k n q p qq pp
        rw [H k n p q pp qq] at A
        rw [H k n q p qq pp] at B
        have S (p q : Nat) : seedCumulative k n p q=seedCumulative k n q p := cumulative_symm _ ih p q
        rw [S q p,S q (p-1),S (q-1) p,Nat.add_comm q p] at B
        omega

end VincularFrontier
