import SuffixGrowth

namespace VincularFrontier

def rowDiscrepancy (b : List Nat) (p q : Nat) : Int :=
  (rowCumulative b (p-1) (q+1) : Int) - generalExtra b (p-1) q - rowCumulative b 0 (p+q)

theorem rowCumulative_above_len (u : List Nat) (p q : Nat) (h : u.length<q) :
    rowCumulative u p q=0 := by
  induction u generalizing p with
  | nil =>
    have hq : ¬q≤0 := by simp only [List.length_nil] at h; omega
    simp [rowCumulative_as_sum,cutAt,show List.range 1=[0] from rfl,hq]
  | cons a u ih =>
    have e : u.length<q := by simp only [List.length_cons] at h; omega
    have e' : ¬q≤u.length+1 := by simp only [List.length_cons] at h; omega
    rw [rowCumulative_cons,ih _ e,ite_eq_right e']

theorem rowCumulative_append_shift (u s : List Nat) (p q : Nat) (hq : 0<q) :
    rowCumulative (u++s) p (q+s.length)=rowCumulative u p q := by
  induction u generalizing p with
  | nil =>
    rw [List.nil_append,rowCumulative_above_len _ _ _ (by omega),rowCumulative_above_len _ _ _ hq]
  | cons a u ih =>
    rw [List.cons_append,rowCumulative_cons,rowCumulative_cons,ih]
    simp only [List.length_append]
    have e : q+s.length≤u.length+s.length+1 ↔ q≤u.length+1 := by omega
    simp [e]

theorem cutCumulative_matrix (L : List (Nat×Nat)) (p q : Nat) :
    cutCumulative L p q + cutCumulative L (p+1) (q+1) =
      L.count (p,q) + cutCumulative L (p+1) q + cutCumulative L p (q+1) := by
  induction L with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨a,b⟩ := z
    simp only [cutCumulative,List.countP_cons,List.count_cons,beq_iff_eq,Prod.mk.injEq,
      decide_eq_true_eq] at ih ⊢
    have point :
        (if p≤a ∧ q≤b then 1 else 0)+(if p+1≤a ∧ q+1≤b then 1 else 0) =
          (if a=p ∧ b=q then 1 else 0)+(if p+1≤a ∧ q≤b then 1 else 0)+
            (if p≤a ∧ q+1≤b then 1 else 0) := by
      split <;> split <;> split <;> split <;> split <;> omega
    omega

theorem rowMatrix_identity (u : List Nat) (p q : Nat) :
    rowCumulative u p q + rowCumulative u (p+1) (q+1) =
      rowMatrix u p q + rowCumulative u (p+1) q + rowCumulative u p (q+1) :=
  cutCumulative_matrix (rowCuts u) p q

theorem rowMatrix_append_shift (u s : List Nat) (p q : Nat) (hq : 0<q) :
    rowMatrix (u++s) p (q+s.length)=rowMatrix u p q := by
  have a := rowMatrix_identity (u++s) p (q+s.length)
  have b := rowMatrix_identity u p q
  rw [show q+s.length+1=(q+1)+s.length by omega] at a
  repeat rw [rowCumulative_append_shift _ _ _ _ (by omega : 0<q)] at a
  repeat rw [rowCumulative_append_shift _ _ _ _ (by omega : 0<q+1)] at a
  omega

theorem rowMatrix_above_len (u : List Nat) (p q : Nat) (h : u.length<q) :
    rowMatrix u p q=0 := by
  have e := rowMatrix_identity u p q
  rw [rowCumulative_above_len u p q h,rowCumulative_above_len u (p+1) q h,
    rowCumulative_above_len u (p+1) (q+1) (by omega),rowCumulative_above_len u p (q+1) (by omega)] at e
  omega

theorem generalExtra_above_len (u : List Nat) (p q : Nat) (h : u.length<q) :
    generalExtra u p q=0 := by
  induction u with
  | nil =>
    have q0 : 0≠q := by simp at h; omega
    simp [generalExtra,show List.range 1=[0] from rfl,cutAt,q0]
  | cons a u ih =>
    have e : u.length<q := by simp only [List.length_cons] at h; omega
    rw [generalExtra_cons,ih e,rowMatrix_above_len u (p-1) q e]
    simp

theorem generalExtra_append_shift (u s : List Nat) (p q : Nat) (hq : 0<q) :
    generalExtra (u++s) p (q+s.length)=generalExtra u p q := by
  induction u with
  | nil => rw [List.nil_append,generalExtra_above_len _ _ _ (by omega),generalExtra_above_len _ _ _ (by simpa using hq)]
  | cons a u ih => rw [List.cons_append,generalExtra_cons,generalExtra_cons,ih,rowMatrix_append_shift _ _ _ _ hq]

theorem rowDiscrepancy_append (u s : List Nat) (p q : Nat) (hq : 0<q) :
    rowDiscrepancy (u++s) p (q+s.length)=rowDiscrepancy u p q := by
  unfold rowDiscrepancy
  rw [show q+s.length+1=(q+1)+s.length by omega,show p+(q+s.length)=(p+q)+s.length by omega,
    rowCumulative_append_shift _ _ _ _ (by omega),rowCumulative_append_shift _ _ _ _ (by omega),
    generalExtra_append_shift _ _ _ _ hq]

theorem rowDiscrepancy_above_len (u : List Nat) (p q : Nat) (h : u.length<q) :
    rowDiscrepancy u p q=0 := by
  rw [rowDiscrepancy,rowCumulative_above_len _ _ _ (by omega),
    generalExtra_above_len _ _ _ h,rowCumulative_above_len _ _ _ (by omega)]
  rfl


theorem int_sum_finite_fibers {α β : Type} [DecidableEq β] (k : α→β) (f : α→Int)
    (L : List α) (H : ∀ b, (((L.filter (fun x=>decide (k x=b))).map f).sum)=0) :
    (L.map f).sum=0 := by
  cases L with
  | nil => rfl
  | cons a L =>
    let U := a::L
    let V := U.filter (fun x=>decide (k x≠k a))
    have partition : ∀ R : List α, (R.map f).sum =
        (((R.filter (fun x=>decide (k x=k a))).map f).sum) +
        (((R.filter (fun x=>decide (k x≠k a))).map f).sum) := by
      intro R
      induction R with
      | nil => rfl
      | cons x R ih =>
        rw [List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
        by_cases e : k x=k a
        · rw [ite_eq_left (decide_eq_true e),ite_eq_right (by intro z; exact (of_decide_eq_true z) e),
            List.map_cons,List.sum_cons]
          omega
        · rw [ite_eq_right (by intro z; exact e (of_decide_eq_true z)),ite_eq_left (decide_eq_true e),
            List.map_cons,List.sum_cons]
          omega
    have zeros : ∀ b, (((V.filter (fun x=>decide (k x=b))).map f).sum)=0 := by
      intro b
      dsimp [V]
      rw [List.filter_filter]
      by_cases e : b=k a
      · have z : (U.filter (fun x=>decide (k x=b) && decide (k x≠k a)))=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro x _
          simp [e]
        rw [z]
        rfl
      · have z : (U.filter (fun x=>decide (k x=b) && decide (k x≠k a)))=
            U.filter (fun x=>decide (k x=b)) := by
          apply List.filter_congr
          intro x _
          by_cases ee : k x=b
          · simp [ee,e]
          · simp [ee]
        rw [z]
        exact H b
    have lt : V.length<U.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨a,List.mem_cons_self,by simp⟩
    have z := int_sum_finite_fibers k f V zeros
    rw [partition U,H (k a)]
    exact Int.zero_add _ |>.trans z
termination_by L.length
decreasing_by
  subst_vars
  exact lt

theorem int_sum_filter_zeros {α : Type} (L : List α) (f : α→Int) (keep : α→Bool)
    (hz : ∀ a∈L, keep a=false → f a=0) :
    (L.map f).sum=((L.filter keep).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hh := ih (fun x hx=>hz x (List.mem_cons_of_mem _ hx))
    cases k : keep a with
    | false => simp [k,hz a List.mem_cons_self k,hh]
    | true => simp [k,hh]

theorem exact_suffix_implies_sum (p q : Nat) (hq : 0<q) (L : List (List Nat))
    (v : ∀ b∈L, PositiveBlocks b)
    (H : ∀ s, PositiveBlocks s →
        ((suffixPrefixes s L).map (fun u=>rowDiscrepancy u p 1)).sum=0) :
    (L.map (fun b=>rowDiscrepancy b p q)).sum=0 := by
  let d := q-1
  let key := fun b : List Nat=>b.drop (b.length-d)
  let f := fun b : List Nat=>rowDiscrepancy b p q
  rw [int_sum_filter_zeros L f (fun b=>decide (q≤b.length)) (by
        intro a _ h
        exact rowDiscrepancy_above_len a p q (by simpa using h))]
  apply int_sum_finite_fibers key f
  intro s
  let F := (L.filter (fun b=>decide (q≤b.length))).filter (fun b=>decide (key b=s))
  by_cases ne : F=[]
  · change (F.map f).sum=0
    rw [ne]
    rfl
  · obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil F ne
    obtain ⟨hb',hs'⟩ := List.mem_filter.mp hb
    obtain ⟨hL,len'⟩ := List.mem_filter.mp hb'
    have len : q≤b.length := of_decide_eq_true len'
    have su : key b=s := of_decide_eq_true hs'
    have ls : s.length=d := by rw [←su]; unfold key; rw [List.length_drop]; dsimp [d]; omega
    have vs : PositiveBlocks s := by
      intro a ha
      rw [←su] at ha
      exact v b hL a (List.mem_of_mem_drop ha)
    have filters : F=L.filter (fun c=>decide (hasSuffix s c ∧ s.length<c.length)) := by
      unfold F
      rw [List.filter_filter]
      apply List.filter_congr
      intro c _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      have k : key c=s ↔ hasSuffix s c := by unfold key hasSuffix; rw [ls]
      rw [k]
      have ee : q≤c.length ↔ s.length<c.length := by dsimp [d] at ls; omega
      rw [ee]
    change (F.map f).sum=0
    have point : F.map f=F.map (fun b=>rowDiscrepancy (prefixBefore s b) p 1) := by
      apply List.map_congr_left
      intro b hb
      rw [filters] at hb
      have hs := (of_decide_eq_true (List.mem_filter.mp hb).2).1
      have eq := rowDiscrepancy_append (prefixBefore s b) s p 1 (by omega)
      rw [hasSuffix_split hs,show 1+s.length=q by dsimp [d] at ls; omega] at eq
      exact eq
    rw [point,filters]
    simpa only [suffixPrefixes,List.map_map,Function.comp_def] using H s vs

theorem iteratePool_right (L : List (List Nat)) (n : Nat) :
    iteratePool L (n+1) = growPool (iteratePool L n) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    change iteratePool (growPool L) (n+1)=growPool (iteratePool (growPool L) n)
    exact ih _

theorem seedDesc_is_iteratePool (k n : Nat) :
    seedDesc k n=iteratePool [List.replicate k 1] n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seedDesc,iteratePool_right,ih,growPool]

theorem int_sum_sub_nat {α : Type} (A B C : α→Nat) (L : List α) :
    (L.map (fun x=>(A x : Int)-B x-C x)).sum =
    (((L.map A).sum : Nat) : Int) - ((L.map B).sum : Nat) - ((L.map C).sum : Nat) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]
    omega

theorem seed_conservation_if_terminal (p : Nat)
    (Hone : ∀ a, allFutureZero (fun u=>rowDiscrepancy u p 1) [[a]])
    (Hdec : ∀ k, allFutureZero (fun u=>rowDiscrepancy u p 1) [List.replicate k 1])
    (k n q : Nat) (hq : 0<q) :
    seedCumulative k n (p-1) (q+1) =
      seedExtra k n (p-1) q + seedCumulative k n 0 (p+q) := by
  have zs : ((seedDesc k n).map (fun b=>rowDiscrepancy b p q)).sum=0 := by
    apply exact_suffix_implies_sum p q hq _ (fun b hb=>(seedDesc_valid _ _ _ hb).1)
    intro s hs
    rw [seedDesc_is_iteratePool]
    change futureSum (fun u=>rowDiscrepancy u p 1)
      (suffixPrefixes s (iteratePool [List.replicate k 1] n)) 0=0
    rw [suffixPrefixes_iterated _ Hone s hs]
    by_cases e : hasSuffix s (List.replicate k 1) ∧ s.length<(List.replicate k 1).length
    · have eq := suffixPrefixes_known s (prefixBefore s (List.replicate k 1)) (by
        intro z
        have zz := hasSuffix_split e.1
        rw [z,List.nil_append] at zz
        rw [←zz] at e
        exact (Nat.lt_irrefl _) e.2)
      rw [hasSuffix_split e.1] at eq
      rw [eq]
      unfold prefixBefore
      rw [List.take_replicate]
      exact Hdec _ _
    · rw [suffixPrefixes_empty _ _ e,futureSum_nil]
  unfold rowDiscrepancy at zs
  rw [int_sum_sub_nat,←seedCumulative_sum,←seedCumulative_sum] at zs
  change (seedCumulative k n (p-1) (q+1) : Int) - (seedExtra k n (p-1) q : Nat) -
    (seedCumulative k n 0 (p+q) : Nat)=0 at zs
  omega

theorem full_cut_symmetry_if_terminal
    (Hone : ∀ p a, allFutureZero (fun u=>rowDiscrepancy u p 1) [[a]])
    (Hdec : ∀ p k, allFutureZero (fun u=>rowDiscrepancy u p 1) [List.replicate k 1])
    (k n : Nat) : (wholeCuts (seedDesc k n)).Perm ((wholeCuts (seedDesc k n)).map Prod.swap) := by
  apply seed_symmetry_if_conservation
  intro k n p q _ hq
  exact seed_conservation_if_terminal p (Hone p) (Hdec p) k n q hq


theorem projected_counts_if_terminal
    (Hone : ∀ p a, allFutureZero (fun u=>rowDiscrepancy u p 1) [[a]])
    (Hdec : ∀ p k, allFutureZero (fun u=>rowDiscrepancy u p 1) [List.replicate k 1])
    (n : Nat) : (aGeneration n).length=(compositions n).length :=
  counts_if_decreasing_seed_symmetry (full_cut_symmetry_if_terminal Hone Hdec) n

end VincularFrontier
