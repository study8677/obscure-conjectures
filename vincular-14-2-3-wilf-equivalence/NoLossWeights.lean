import NoLossParents

namespace VincularFrontier

def fullWeight (k : Nat) (c : List Nat) : Nat :=
  if k≤c.sum then (seedDesc k (c.sum-k)).count c else 0

theorem fullWeight_rev (k : Nat) (c : List Nat) (hc : PositiveBlocks c) (big : k<c.sum) :
    fullWeight k c = ((noLossParents c).map (fullWeight k)).sum := by
  let n:=c.sum-k-1
  have e : c.sum=k+n+1 := by dsimp [n]; omega
  rw [fullWeight,ite_eq_left (Nat.le_of_lt big)]
  have a1 : c.sum-k=n+1 := by omega
  rw [a1,noLoss_count_reverse k n c hc e]
  congr 1
  apply List.map_congr_left
  intro p hp
  have eq := noLossParent_mass p c hc hp
  rw [fullWeight,ite_eq_left (show k≤p.sum by omega),show p.sum-k=n by omega]

theorem ones_positive (m : Nat) : PositiveBlocks (List.replicate m 1) := by
  intro x hx
  have e := (List.mem_replicate.mp hx).2
  omega

theorem ones_parent (m : Nat) : noLossParents (List.replicate (m+1) 1)=[List.replicate m 1] := by
  cases m with
  | zero => rfl
  | succ m => rfl

theorem fullWeight_ones (k m : Nat) :
    fullWeight k (List.replicate m 1) = if k≤m then 1 else 0 := by
  induction m with
  | zero =>
    by_cases e : k=0
    · subst k; rfl
    · have h : ¬k≤0 := by omega
      simp [fullWeight,h]
  | succ m ih =>
    by_cases e : k≤m
    · rw [ite_eq_left (show k≤m+1 by omega),
        fullWeight_rev _ _ (ones_positive _) (by rw [sum_one_replicate]; omega),
        ones_parent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      rw [ih,ite_eq_left e]
    · by_cases h : k=m+1
      · subst k
        simp [fullWeight,seedDesc]
      · have g : ¬k≤m+1 := by omega
        simp [fullWeight,g]

theorem form_mass (i d s : Nat) :
    (List.replicate i 1++(d+1)::List.replicate s 1).sum=i+(d+1)+s := by
  rw [List.sum_append,List.sum_cons,sum_one_replicate,sum_one_replicate]
  omega

theorem weight_zero_for_nonones (k : Nat) (b : List Nat) (h : b.sum≤k)
    (no : b≠List.replicate k 1) : fullWeight k b=0 := by
  unfold fullWeight
  by_cases e : k≤b.sum
  · rw [ite_eq_left e,show b.sum-k=0 by omega]
    simp [seedDesc,Ne.symm no]
  · rw [ite_eq_right e]

theorem weight_peel (k i d s : Nat) (hd : 0<d) :
    fullWeight k (List.replicate (i+1) 1++(d+1)::List.replicate s 1)=
      fullWeight k (List.replicate i 1++(d+1)::List.replicate s 1) := by
  let b:=List.replicate i 1++(d+1)::List.replicate s 1
  have ec : List.replicate (i+1) 1++(d+1)::List.replicate s 1=1::b := by
    rw [List.replicate_succ,List.cons_append]
  have pos : PositiveBlocks b := by
    intro x h
    rcases List.mem_append.mp h with hx|hx
    · exact ones_positive _ x hx
    · rcases List.mem_cons.mp hx with h|h
      · omega
      · exact ones_positive _ x h
  have ne (j : Nat) : b≠List.replicate j 1 := by
    intro e
    have m : d+1∈b := List.mem_append_right _ List.mem_cons_self
    have w := (List.mem_replicate.mp (e ▸ m)).2
    omega
  have nc (j : Nat) : (1::b)≠List.replicate j 1 := by
    intro e
    have m : d+1∈b := List.mem_append_right _ List.mem_cons_self
    have w := (List.mem_replicate.mp (e ▸ List.mem_cons_of_mem 1 m)).2
    omega
  have hp : PositiveBlocks (1::b) := by
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · omega
    · exact pos x h
  rw [ec]
  by_cases h : k<(1::b).sum
  · rw [fullWeight_rev _ _ hp h]
    change ((noLossParents (1::b)).map (fullWeight k)).sum=fullWeight k b
    cases e : b with
    | nil =>
      have m : d+1∈b := List.mem_append_right _ List.mem_cons_self
      simp [e] at m
    | cons a t =>
      change ([a::t].map (fullWeight k)).sum=fullWeight k (a::t)
      simp
  · rw [weight_zero_for_nonones _ _ (by omega) (nc k),
      weight_zero_for_nonones _ _ (by simpa only [List.sum_cons] using (show b.sum≤k from by
        change ¬k<1+b.sum at h; omega)) (ne k)]

theorem weight_peel_all (k i d s : Nat) (hd : 0<d) :
    fullWeight k (List.replicate i 1++(d+1)::List.replicate s 1)=
      fullWeight k ((d+1)::List.replicate s 1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [weight_peel _ _ _ _ hd,ih]


theorem sum_range_reflect (d : Nat) (f : Nat→Nat) :
    ((List.range d).map (fun j=>f (d-j))).sum=((List.range d).map (fun j=>f (j+1))).sum := by
  have er : (List.range d).reverse=(List.range d).map (fun j=>d-1-j) := by
    have g := (List.reverse_range' (s:=0) (n:=d))
    simpa only [←List.range_eq_range',Nat.zero_add] using g
  have D : ((List.range d).map (fun j=>f (d-j)))=
      (List.range d).reverse.map (fun j=>f (j+1)) := by
    rw [er,List.map_map]
    apply List.map_congr_left
    intro j hj
    have b := List.mem_range.mp hj
    change f (d-j)=f (d-1-j+1)
    rw [show d-j=d-1-j+1 by omega]
  rw [D,List.map_reverse,List.sum_reverse]

theorem weight_singleBlock (k d s : Nat) (hd : 0<d) :
    fullWeight k ((d+1)::List.replicate s 1)=singleBlock k d s := by
  induction s generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      by_cases h : d+2≤k
      · rw [singleBlock,ite_eq_left h,weight_zero_for_nonones _ _ (by simpa using h)]
        intro e
        have m : d+2∈(d+1+1)::List.replicate 0 1 := List.mem_cons_self
        have q := (List.mem_replicate.mp (e ▸ m)).2
        omega
      · have pos : PositiveBlocks ((d+2)::List.replicate 0 1) := by
          intro x hx; simp at hx; omega
        rw [singleBlock,ite_eq_right h,fullWeight_rev _ _ pos (by simpa using h)]
        change fullWeight k (List.replicate (d+2-1) 1)+0=1
        rw [fullWeight_ones,ite_eq_left (show k≤d+2-1 by omega)]
  | succ s ih =>
    cases d with
    | zero => omega
    | succ d =>
      by_cases h : d+2+(s+1)≤k
      · rw [singleBlock,ite_eq_left h,weight_zero_for_nonones _ _ (by simpa [List.sum_cons,sum_one_replicate] using h)]
        intro e
        have m : d+2∈(d+1+1)::List.replicate (s+1) 1 := List.mem_cons_self
        have q := (List.mem_replicate.mp (e ▸ m)).2
        omega
      · have pos : PositiveBlocks ((d+2)::List.replicate (s+1) 1) := by
          intro x hx
          exact (List.mem_cons.mp hx).elim (fun e=>by omega) (ones_positive _ x)
        rw [singleBlock,ite_eq_right h,fullWeight_rev _ _ pos (by
          simp only [List.sum_cons,sum_one_replicate]; omega)]
        rw [List.replicate_succ]
        unfold noLossParents
        rw [List.map_map,List.range_succ,List.map_append,List.sum_append]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
        have last : fullWeight k
            ((fun j=>List.replicate j 1++(1+(d+2-1-j))::List.replicate s 1) (d+1))=1 := by
          change fullWeight k (List.replicate (d+1) 1++(1+(d+2-1-(d+1)))::List.replicate s 1)=1
          rw [show d+2-1-(d+1)=0 by omega,Nat.add_zero,←List.replicate_succ,List.replicate_append_replicate,
            fullWeight_ones,ite_eq_left (show k≤d+1+(s+1) by omega)]
        change ((List.range (d+1)).map _).sum +
            fullWeight k ((fun j=>List.replicate j 1++(1+(d+2-1-j))::List.replicate s 1) (d+1)) = _
        rw [last,Nat.add_comm _ 1]
        congr 1
        rw [←sum_range_reflect (d+1) (fun j=>singleBlock k j s)]
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        have jb := List.mem_range.mp hj
        have e : 1+(d+2-1-j)=(d+1-j)+1 := by omega
        change fullWeight k (List.replicate j 1++(1+(d+2-1-j))::List.replicate s 1)=_
        rw [e,weight_peel_all _ _ _ _ (by omega),ih _ (by omega)]


theorem all_ones_of_length_sum (b : List Nat) (h : PositiveBlocks b) :
    b.length≤b.sum ∧ (b.length=b.sum → b=List.replicate b.length 1) := by
  induction b with
  | nil => exact ⟨Nat.le_refl _,fun _=>rfl⟩
  | cons a t ih =>
    have pos := h a List.mem_cons_self
    have bt := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    have e : (a::t).length≤(a::t).sum := by simp only [List.length_cons,List.sum_cons]; omega
    refine ⟨e,?_⟩
    intro eq
    simp only [List.length_cons,List.sum_cons] at eq
    have ea : a=1 := by omega
    have et : t.length=t.sum := by omega
    rw [List.length_cons,List.replicate_succ,ea,←bt.2 et]

theorem noLoss_marked_shapes (k n : Nat) (b : List Nat) (hb : b∈seedDesc k n)
    (r : Nat × List Nat) (hr : r∈retainedCuts b)
    (hn : r.1+r.2.length=k+n) :
    b=List.replicate (k+n) 1 ∨
      ∃ d, 0<d ∧ d≤r.1 ∧ 0<r.2.length ∧
        b=List.replicate (r.1-d) 1++(d+1)::List.replicate (r.2.length-1) 1 := by
  have hv := seedDesc_valid k n b hb
  have pm := retained_total_le 0 b r hv.1 hr
  have qp := retained_positive b hv.1 0 r hr
  have qs := all_ones_of_length_sum _ qp
  have eqSum : r.2.length=r.2.sum := by omega
  have mass : b.sum=k+n := by omega
  have tot : r.1+r.2.sum=0+b.sum := by omega
  rcases retained_of_no_loss 0 b r hv.1 hr tot with ⟨j,h,e⟩|⟨j,d,x,s,lt,h,e⟩
  · left
    have eq : j=k+n := by rw [h,sum_one_replicate] at mass; exact mass
    rw [h,eq]
  · have qt := qs.2 eqSum
    have eq' : (x-d)::s=List.replicate ((x-d)::s).length 1 := by rw [←(Prod.mk.inj e).2]; exact qt
    rw [List.length_cons,List.replicate_succ] at eq'
    have g := List.cons.inj eq'
    by_cases dz : d=0
    · left
      subst d
      simp only [Nat.sub_zero] at g
      rw [h,g.1,g.2,←List.replicate_succ,List.replicate_append_replicate]
      have q : j+(s.length+1)=k+n := by
        rw [h,List.sum_append,sum_one_replicate,List.sum_cons,g.1,g.2,sum_one_replicate] at mass
        omega
      rw [q]
    · right
      have px : r.1=j+d := by rw [(Prod.mk.inj e).1,Nat.zero_add]
      have sx : r.2.length=s.length+1 := by rw [(Prod.mk.inj e).2,List.length_cons]
      refine ⟨d,by omega,by omega,by omega,?_⟩
      rw [px,sx,Nat.add_sub_cancel,Nat.add_sub_cancel,h]
      have ex : x=d+1 := by have z:=g.1; omega
      have pp := g.2
      rw [ex,pp]
      simp only [List.length_replicate]


theorem noLoss_diagonal_ones (p q : Nat) :
    (p,q)∈wholeCuts [List.replicate (p+q) 1] := by
  unfold wholeCuts retainedCuts
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,cut_repeat_ones]
  rw [List.map_map]
  have h : p<p+q+1 := by omega
  refine List.mem_map.mpr ⟨p,List.mem_range.mpr h,?_⟩
  simp [List.length_replicate,show p+q-p=q by omega]

theorem noLoss_diagonal_one_block (p q d : Nat) (dp : d≤p) (hq : 0<q) :
    (p,q)∈wholeCuts [List.replicate (p-d) 1++(d+1)::List.replicate (q-1) 1] := by
  unfold wholeCuts retainedCuts
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.mem_map.mpr
  refine ⟨(p,1::List.replicate (q-1) 1),?_,?_⟩
  · have e := append_ones_cut_inside 0 (p-d) d (d+1) (List.replicate (q-1) 1) (by omega)
    simpa only [Nat.zero_add,show p-d+d=p by omega,Nat.add_sub_cancel_left] using e
  · simp [List.length_replicate,show q-1+1=q by omega]


theorem retained_suffix_len_le (i : Nat) (b : List Nat) (p : Nat × List Nat)
    (h : p∈retainedCutsAux i b) : p.2.length≤b.length := by
  induction b generalizing i p with
  | nil =>
    simp only [retainedCutsAux,List.mem_singleton] at h
    subst p
    exact Nat.le_refl _
  | cons a t ih =>
    rcases List.mem_append.mp h with he|he
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact Nat.le_refl _
    · have ha := ih (i+1) p he
      simp only [List.length_cons]
      omega

theorem cut_pairs_nodup (i : Nat) (b : List Nat) :
    ((retainedCutsAux i b).map (fun p=>(p.1,p.2.length))).Nodup := by
  induction b generalizing i with
  | nil => simp [retainedCutsAux]
  | cons a t ih =>
    rw [retainedCutsAux,List.map_append,List.map_map,List.nodup_append]
    refine ⟨?_,ih (i+1),?_⟩
    · apply map_nodup_on _ _ List.nodup_range
      intro j hj k hk e
      have ha := (Prod.mk.inj e).1
      change i+j=i+k at ha
      omega
    · intro x hx y hy e
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      have g := retained_suffix_len_le (i+1) t p hp
      have h := (Prod.mk.inj e).2
      change t.length+1=p.2.length at h
      omega

theorem weight_of_marked_shape (k p q d : Nat) (hd : 0<d) (_dp : d≤p) (_hq : 0<q) :
    fullWeight k (List.replicate (p-d) 1++(d+1)::List.replicate (q-1) 1)=
      singleBlock k d (q-1) := by
  rw [weight_peel_all _ _ _ _ hd,weight_singleBlock _ _ _ hd]


def diagonalShape (p q d : Nat) : List Nat :=
  List.replicate (p-d) 1++(d+1)::List.replicate (q-1) 1
def diagonalShapes (p q : Nat) : List (List Nat) :=
  (List.replicate (p+q) 1)::(if q=0 then [] else (List.range p).map (fun j=>diagonalShape p q (j+1)))

theorem marked_distinguishes (p q d e : Nat) (hd : 0<d)
    (h : diagonalShape p q d=diagonalShape p q e) : d=e := by
  have m : d+1∈diagonalShape p q d := List.mem_append_right _ List.mem_cons_self
  rw [h,diagonalShape,List.mem_append,List.mem_cons] at m
  rcases m with a|a|a
  · have g := (List.mem_replicate.mp a).2
    omega
  · omega
  · have g := (List.mem_replicate.mp a).2
    omega

theorem diagonalShapes_nodup (p q : Nat) : (diagonalShapes p q).Nodup := by
  unfold diagonalShapes
  by_cases e : q=0
  · simp [e]
  · rw [ite_eq_right e,List.nodup_cons]
    refine ⟨?_,map_nodup_on _ _ List.nodup_range (fun a _ b _ he=>by
      have w := marked_distinguishes p q (a+1) (b+1) (by omega) he
      omega)⟩
    intro h
    obtain ⟨j,_,r⟩ := List.mem_map.mp h
    have m : j+1+1∈diagonalShape p q (j+1) := List.mem_append_right _ List.mem_cons_self
    rw [r] at m
    have w := (List.mem_replicate.mp m).2
    omega

theorem shape_mem_cut_iff (k n p q : Nat) (h : p+q=k+n) (b : List Nat) (hb : b∈seedDesc k n) :
    b∈diagonalShapes p q ↔ (p,q)∈wholeCuts [b] := by
  constructor
  · intro m
    rcases List.mem_cons.mp m with r|r
    · subst b
      exact noLoss_diagonal_ones p q
    · have qp : 0<q := by
        by_cases z : q=0
        · simp only [z,ite_true,List.not_mem_nil] at r
        · omega
      rw [ite_eq_right (show q≠0 by omega)] at r
      obtain ⟨j,hi,rfl⟩ := List.mem_map.mp r
      exact noLoss_diagonal_one_block p q (j+1) (List.mem_range.mp hi) qp
  · intro m
    simp only [wholeCuts,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] at m
    obtain ⟨r,rm,e⟩ := m
    have er := Prod.mk.inj e
    rcases noLoss_marked_shapes k n b hb r rm (by omega) with he|⟨d,d0,dp,q0,he⟩
    · exact List.mem_cons.mpr (Or.inl (he.trans (congrArg (fun t=>List.replicate t 1) h.symm)))
    · apply List.mem_cons_of_mem
      have qn : q≠0 := by omega
      simp only [ite_eq_right qn]
      refine List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),?_⟩
      unfold diagonalShape
      rw [show d-1+1=d by omega]
      rw [er.1,er.2] at he
      exact he.symm


theorem diagonal_weight_sum (k p q : Nat) (mass : k≤p+q) :
    ((diagonalShapes p q).map (fullWeight k)).sum=diagonalSum k p q := by
  unfold diagonalShapes
  simp only [List.map_cons,List.sum_cons,fullWeight_ones,ite_eq_left mass]
  cases q with
  | zero => rfl
  | succ q =>
    rw [ite_eq_right (Nat.succ_ne_zero q),List.map_map]
    unfold diagonalSum
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact weight_of_marked_shape k p (q+1) (j+1) (by omega) (List.mem_range.mp hj) (by omega)

theorem count_wholeCuts_on_boundary (k n p q : Nat) (h : p+q=k+n) :
    (wholeCuts (seedDesc k n)).count (p,q)=diagonalSum k p q := by
  unfold wholeCuts
  rw [List.count_flatMap]
  let L := seedDesc k n
  let R := diagonalShapes p q
  have a : (L.map (List.count (p,q) ∘ (fun b=>(retainedCuts b).map (fun z=>(z.1,z.2.length)))))=
      L.map R.count := by
    apply List.map_congr_left
    intro b hb
    simp only [Function.comp_apply]
    unfold retainedCuts
    rw [List.Nodup.count (cut_pairs_nodup 0 b),List.Nodup.count (diagonalShapes_nodup p q)]
    have e := shape_mem_cut_iff k n p q h b hb
    simp only [wholeCuts,retainedCuts,List.flatMap_cons,List.flatMap_nil,List.append_nil] at e
    by_cases m : b∈R
    · rw [ite_eq_left m,ite_eq_left (e.mp m)]
    · rw [ite_eq_right m,ite_eq_right (fun a=>m (e.mpr a))]
  rw [a,sum_counts_flip]
  have wm : R.map L.count=R.map (fullWeight k) := by
    apply List.map_congr_left
    intro b hb
    have s : b.sum=p+q := by
      rcases List.mem_cons.mp hb with e|e
      · rw [e,sum_one_replicate]
      · have q0 : 0<q := by
          by_cases z : q=0
          · simp [z] at e
          · omega
        rw [ite_eq_right (show q≠0 by omega)] at e
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
        have jp := List.mem_range.mp hj
        unfold diagonalShape
        rw [form_mass]
        omega
    rw [fullWeight,ite_eq_left (by omega),show b.sum-k=n by omega]
  rw [wm,diagonal_weight_sum k p q (by omega)]

/-- Exact top-diagonal symmetry, all decreasing seeds and depths. -/
theorem seed_cut_top_diagonal (k n p q : Nat) (h : p+q=k+n) :
    (wholeCuts (seedDesc k n)).count (p,q)=(wholeCuts (seedDesc k n)).count (q,p) := by
  rw [count_wholeCuts_on_boundary k n p q h,
    count_wholeCuts_on_boundary k n q p (by omega),diagonalSum_symmetric]

end VincularFrontier
