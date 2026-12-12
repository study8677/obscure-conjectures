import DefectOneTransfer

namespace VincularFrontier

def bumpHead : List Nat → List Nat
  | [] => []
  | a::t => (a+1)::t

def extraShapes (u v : Nat) : List (List Nat) :=
  if u=0 then [] else (diagonalShapes (u-1) v).map (List.cons 2)

def extraWeight (k u v : Nat) : Nat := ((extraShapes u v).map (fullWeight k)).sum

theorem diag_shape_facts (p q : Nat) (b : List Nat) (h : b∈diagonalShapes p q) :
    b.sum=p+q ∧ PositiveBlocks b := by
  rcases List.mem_cons.mp h with e|e
  · subst b
    exact ⟨sum_one_replicate _,ones_positive _⟩
  · by_cases z : q=0
    · simp [z] at e
    · rw [ite_eq_right z] at e
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
      have jp := List.mem_range.mp hj
      refine ⟨?_,?_⟩
      · unfold diagonalShape
        rw [form_mass]
        omega
      · intro x hx
        rcases List.mem_append.mp hx with l|r
        · exact ones_positive _ x l
        · exact (List.mem_cons.mp r).elim (fun h=>by omega) (ones_positive _ x)

theorem weight_prepend_one_when_mass (k : Nat) (b : List Nat) (hb : PositiveBlocks b) (h : k≤b.sum) :
    fullWeight k (1::b)=fullWeight k b := by
  have pos : PositiveBlocks (1::b) := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e=>by omega) (hb x)
  rw [fullWeight_rev _ _ pos (by rw [List.sum_cons]; omega)]
  cases b with
  | nil => rfl
  | cons a t =>
    change ([(a::t)].map (fullWeight k)).sum=fullWeight k (a::t)
    simp

theorem sum_zero_map {A : Type} (l : List A) : (l.map (fun _=>0 : A→Nat)).sum=0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.zero_add]

theorem one_prefix_weight_sum (k p q : Nat) (h : k≤p+q+1) :
    ((diagonalShapes p q).map (fun b=>fullWeight k (1::b))).sum=diagonalSum k p q := by
  by_cases hh : k≤p+q
  · rw [←diagonal_weight_sum k p q hh]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have he := diag_shape_facts p q b hb
    exact weight_prepend_one_when_mass k b he.2 (by rwa [he.1])
  · have K : k=p+q+1 := by omega
    subst k
    rw [diagonalSum_below _ _ _ (by omega)]
    unfold diagonalShapes
    simp only [List.map_cons,List.sum_cons]
    have eo : fullWeight (p+q+1) (1::List.replicate (p+q) 1)=1 := by
      rw [←List.replicate_succ,fullWeight_ones,ite_eq_left (Nat.le_refl _)]
    rw [eo]
    suffices ((if q=0 then [] else (List.range p).map (fun j=>diagonalShape p q (j+1))).map
      (fun b=>fullWeight (p+q+1) (1::b))).sum=0 by omega
    by_cases q0 : q=0
    · simp [q0]
    · rw [ite_eq_right q0,List.map_map]
      have e : ((List.range p).map ((fun b=>fullWeight (p+q+1) (1::b)) ∘ fun j=>diagonalShape p q (j+1))) =
          (List.range p).map (fun _=>0) := by
        apply List.map_congr_left
        intro j hj
        have m : diagonalShape p q (j+1)∈diagonalShapes p q := by
          apply List.mem_cons_of_mem
          rw [ite_eq_right q0]
          exact List.mem_map.mpr ⟨j,hj,rfl⟩
        have p0 := (diag_shape_facts p q _ m).1
        apply weight_zero_for_nonones
        · rw [List.sum_cons,p0]
          omega
        · intro E
          have t : j+1+1∈1::diagonalShape p q (j+1) := List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self)
          rw [E] at t
          have z := (List.mem_replicate.mp t).2
          omega
      rw [e,sum_zero_map]

theorem bump_diagonal_shapes (u v : Nat) (v0 : 0<v) :
    (diagonalShapes u v).map bumpHead =
      extraShapes u v ++ [(u+2)::List.replicate (v-1) 1] := by
  cases u with
  | zero =>
    have v' : v=(v-1)+1 := by omega
    rw [diagonalShapes,extraShapes,ite_eq_left rfl,ite_eq_right (show v≠0 by omega)]
    simp only [Nat.zero_add,List.range_zero,List.map_nil,List.map_cons,List.nil_append]
    have e : bumpHead (List.replicate v 1)=2::List.replicate (v-1) 1 := by
      have e : List.replicate v 1=1::List.replicate (v-1) 1 := (congrArg (fun n=> List.replicate n 1) v').trans List.replicate_succ
      rw [e]
      rfl
    rw [e]
  | succ u =>
    rw [diagonalShapes,extraShapes,ite_eq_right (Nat.succ_ne_zero u),Nat.add_sub_cancel,
      diagonalShapes,ite_eq_right (show v≠0 by omega),ite_eq_right (show v≠0 by omega)]
    simp only [List.map_cons,List.map_map,List.cons_append]
    have e : bumpHead (List.replicate (u+1+v) 1)=2::List.replicate (u+v) 1 := by
      rw [show u+1+v=u+v+1 by omega,List.replicate_succ]
      rfl
    rw [e]
    congr 1
    rw [List.range_succ,List.map_append]
    congr 1
    · apply List.map_congr_left
      intro j hj
      have jp := List.mem_range.mp hj
      simp only [Function.comp_apply,diagonalShape]
      rw [show u+1-(j+1)=(u-(j+1))+1 by omega,List.replicate_succ,List.cons_append]
      rfl
    · simp only [List.map_cons,List.map_nil,Function.comp_apply,diagonalShape,Nat.sub_self,List.replicate_zero,List.nil_append,bumpHead]

theorem fullWeight_two_parent (k : Nat) (t : List Nat) (ht : PositiveBlocks t) (ne : t≠[])
    (h : k<2+t.sum) :
    fullWeight k (2::t)=fullWeight k (1::t)+fullWeight k (bumpHead t) := by
  have pos : PositiveBlocks (2::t) := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e=>by omega) (ht x)
  rw [fullWeight_rev _ _ pos h]
  cases t with
  | nil => contradiction
  | cons a s =>
    change fullWeight k ((a+1)::s)+fullWeight k (1::a::s)+0=_
    simp only [Nat.zero_add,bumpHead,Nat.add_comm]

theorem extraWeight_step (k u v : Nat) (v0 : 0<v) (h : k<u+1+v+1) :
    extraWeight k (u+1) v = diagonalSum k (u+1) v + extraWeight k u v := by
  unfold extraWeight
  rw [extraShapes,ite_eq_right (Nat.succ_ne_zero u),Nat.add_sub_cancel,List.map_map]
  have E : ((diagonalShapes u v).map (fullWeight k ∘ List.cons 2)) =
      (diagonalShapes u v).map (fun t=>fullWeight k (1::t)+fullWeight k (bumpHead t)) := by
    apply List.map_congr_left
    intro t ht
    have w := diag_shape_facts u v t ht
    apply fullWeight_two_parent k t w.2 _ (by omega)
    intro e
    rw [e,List.sum_nil] at w
    omega
  rw [E,sum_pointwise_add,one_prefix_weight_sum k u v (by omega)]
  change diagonalSum k u v + ((diagonalShapes u v).map (fullWeight k ∘ bumpHead)).sum = _
  rw [←List.map_map,bump_diagonal_shapes u v v0,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [show u+2=u+1+1 by omega,weight_singleBlock k (u+1) (v-1) (by omega)]
  cases v with
  | zero => omega
  | succ v =>
    simp only [Nat.add_sub_cancel,diagonalSum]
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

theorem extraWeight_below (k u v : Nat) (h : u+v+1≤k) :
    extraWeight k u v=0 := by
  unfold extraWeight extraShapes
  by_cases u0 : u=0
  · simp [u0]
  · rw [ite_eq_right u0,List.map_map]
    have eq : ((diagonalShapes (u-1) v).map (fullWeight k ∘ List.cons 2))=
        (diagonalShapes (u-1) v).map (fun _=>0) := by
      apply List.map_congr_left
      intro a ha
      have e := (diag_shape_facts (u-1) v a ha).1
      apply weight_zero_for_nonones
      · change 2+a.sum≤k; omega
      · intro h
        have m : 2∈2::a := List.mem_cons_self
        rw [h] at m
        have q := (List.mem_replicate.mp m).2
        omega
    rw [eq,sum_zero_map]

theorem boundary_positive (k u v : Nat) : 0<boundary k u v := by
  induction u with
  | zero => simp [boundary]
  | succ u ih =>
    cases v with
    | zero => simp [boundary]
    | succ v =>
      rw [boundary]
      split <;> omega

theorem extraWeight_formula (k u v : Nat) (v0 : 0<v) :
    extraWeight k u v=boundary k u (v+1)-1 := by
  induction u with
  | zero => simp [extraWeight,extraShapes,boundary]
  | succ u ih =>
    by_cases h : u+1+v+1≤k
    · rw [extraWeight_below k _ _ h,boundary_below_seed k _ _ (by omega)]
    · rw [extraWeight_step k u v v0 (by omega),diagonalSum_eq_boundary,ih]
      have B : boundary k (u+1) (v+1)=boundary k u (v+1)+boundary k (u+1) v := by
        rw [boundary,ite_eq_right (show ¬u+1+v+1≤k by omega)]
      rw [B]
      have pos := boundary_positive k u (v+1)
      omega


theorem mass_row_shape (u v : Nat) (b : List Nat) (pos : PositiveBlocks b)
    (mass : b.sum=u+v) (row : (u,v)∈rowCuts b) : b∈diagonalShapes u v := by
  unfold rowCuts retainedCuts at row
  obtain ⟨r,hr,h⟩ := List.mem_map.mp row
  have er := Prod.mk.inj h
  have bound := retained_total_le 0 b r pos hr
  have qp := retained_positive b pos 0 r hr
  have qs := all_ones_of_length_sum _ qp
  have eqSum : r.2.length=r.2.sum := by omega
  have tot : r.1+r.2.sum=0+b.sum := by omega
  rcases retained_of_no_loss 0 b r pos hr tot with ⟨j,hb,e⟩|⟨j,d,x,s,dx,hb,e⟩
  · have eq : j=u+v := by rw [hb,sum_one_replicate] at mass; exact mass
    exact List.mem_cons.mpr (Or.inl (hb.trans (congrArg (fun t=>List.replicate t 1) eq)))
  · have qt := qs.2 eqSum
    have eq' : (x-d)::s=List.replicate ((x-d)::s).length 1 := by rw [←(Prod.mk.inj e).2]; exact qt
    rw [List.length_cons,List.replicate_succ] at eq'
    have g := List.cons.inj eq'
    by_cases dz : d=0
    · apply List.mem_cons.mpr
      apply Or.inl
      subst d
      simp only [Nat.sub_zero] at g
      rw [hb,g.1,g.2,←List.replicate_succ,List.replicate_append_replicate]
      have q : j+(s.length+1)=u+v := by
        rw [hb,List.sum_append,sum_one_replicate,List.sum_cons,g.1,g.2,sum_one_replicate] at mass
        omega
      rw [q]
    · apply List.mem_cons_of_mem
      have px : u=j+d := by rw [←er.1,(Prod.mk.inj e).1,Nat.zero_add]
      have sx : v=s.length+1 := by rw [←er.2,(Prod.mk.inj e).2,List.length_cons]
      have vn : v≠0 := by omega
      rw [ite_eq_right vn]
      apply List.mem_map.mpr
      refine ⟨d-1,List.mem_range.mpr (by omega),?_⟩
      unfold diagonalShape
      rw [show d-1+1=d by omega,px,sx,Nat.add_sub_cancel,Nat.add_sub_cancel,hb]
      have ex : x=d+1 := by have z:=g.1; omega
      have pp := g.2
      rw [ex,pp]
      simp only [List.length_replicate]

theorem shape_has_cut (p q : Nat) (b : List Nat) (hb : b∈diagonalShapes p q) : (p,q)∈rowCuts b := by
  suffices e : (p,q)∈wholeCuts [b] by simpa only [wholeCuts,List.flatMap_cons,List.flatMap_nil,List.append_nil,rowCuts] using e
  rcases List.mem_cons.mp hb with r|r
  · subst b
    exact noLoss_diagonal_ones p q
  · by_cases z : q=0
    · simp [z] at r
    · rw [ite_eq_right z] at r
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp r
      exact noLoss_diagonal_one_block p q (j+1) (List.mem_range.mp hj) (by omega)

theorem extra_shape_facts (u v : Nat) (b : List Nat) (h : b∈extraShapes u v) :
    ∃ t, b=2::t ∧ t∈diagonalShapes (u-1) v ∧ 0<u ∧ b.sum=u+v+1 := by
  by_cases ud : u=0
  · simp [extraShapes,ud] at h
  · rw [extraShapes,ite_eq_right ud] at h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have q := (diag_shape_facts (u-1) v t ht).1
    exact ⟨t,rfl,ht,by omega,by change 2+t.sum=u+v+1; omega⟩

theorem cutExcess_shape (b : List Nat) (v : PositiveBlocks b) (u q : Nat)
    (mass : b.sum≤u+q+1) :
    cutExcess b u q=if b∈extraShapes u q then 1 else 0 := by
  let L := List.range (b.sum+1)
  have eq : (L.map (fun j=> if (prefMax b j,(cutAt b j).2.length)=(u,q)
        then firstCompleted b j-1 else 0)) =
      L.map (fun j=>if b∈extraShapes u q ∧ (prefMax b j,(cutAt b j).2.length)=(u,q) then 1 else 0) := by
    apply List.map_congr_left
    intro j hj
    have jb : j≤b.sum := Nat.le_of_lt_succ (List.mem_range.mp hj)
    by_cases hr : (prefMax b j,(cutAt b j).2.length)=(u,q)
    · have slack := firstCompleted_slack b v j jb
      have ⟨eu,eq⟩ := Prod.mk.inj hr
      rw [eu,eq] at slack
      have fpos := firstCompleted_positive b v j
      have bound : firstCompleted b j≤2 := by omega
      by_cases f : firstCompleted b j=2
      · have ms : b.sum=u+q+1 := by omega
        have mem : b∈extraShapes u q := by
          cases b with
          | nil => simp [firstCompleted] at f
          | cons x t =>
            have jx : x≤j := by
              by_cases p : x≤j
              · exact p
              · simp [firstCompleted,ite_eq_right p] at f
            have ex : x=2 := by simpa only [firstCompleted,ite_eq_left jx] using f
            subst x
            rw [prefMax,ite_eq_left jx] at eu
            rw [cutAt,ite_eq_right (show ¬j<2 by omega)] at eq
            change (cutAt t (j-2)).2.length=q at eq
            have hu : u≠0 := by omega
            rw [extraShapes,ite_eq_right hu]
            refine List.mem_map.mpr ⟨t,?_,rfl⟩
            have m : t.sum=u-1+q := by change 2+t.sum=u+q+1 at ms; omega
            apply mass_row_shape (u-1) q t (fun a ha=>v a (List.mem_cons_of_mem _ ha)) m
            rw [rowCuts_offsets]
            refine List.mem_map.mpr ⟨j-2,List.mem_range.mpr (by change j≤2+t.sum at jb; omega),?_⟩
            exact Prod.ext (by omega) eq
        simp [hr,f,mem]
      · have ff : firstCompleted b j=1 := by omega
        have no : b∉extraShapes u q := by
          intro h
          obtain ⟨t,rfl,ht,up,ms⟩ := extra_shape_facts _ _ _ h
          have j2 : j<2 := by
            by_cases jj : j<2
            · exact jj
            · have jj' : 2≤j := by omega
              have g : firstCompleted (2::t) j=2 := by simp [firstCompleted,ite_eq_left jj']
              exact False.elim (f g)
          rw [prefMax,ite_eq_right (show ¬2≤j by omega)] at eu
          have u1 : u=1 := by omega
          rw [u1] at ht
          have t1 : t=List.replicate q 1 := by simpa [diagonalShapes] using ht
          rw [cutAt,ite_eq_left j2,t1] at eq
          simp [List.length_cons] at eq
        simp [hr,ff,no]
    · simp [hr]
  unfold cutExcess
  rw [eq]
  by_cases h : b∈extraShapes u q
  · rw [ite_eq_left h]
    have ⟨t,r,ht,u0,ms⟩ := extra_shape_facts _ _ _ h
    have new : (u,q)∈rowCuts b := by
      have R := shape_has_cut (u-1) q t ht
      rw [r,rowCuts_new]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨(u-1,q),R,by simp [show u-1+1=u by omega]⟩
    have m := List.Nodup.count (cut_pairs_nodup 0 b) (a:=(u,q))
    change cutCount b u q=(if (u,q)∈rowCuts b then 1 else 0) at m
    rw [ite_eq_left new] at m
    rw [cutCount_as_sum] at m
    simpa [h,cutCount,rowCuts] using m
  · rw [ite_eq_right h]
    simp [h,sum_zero_map]

theorem seed_excess_formula (k n u q : Nat) (hq : 0<q) (mass : u+q+1=k+n) :
    (((seedDesc k n).map (fun b=>cutExcess b u q)).sum)=boundary k u (q+1)-1 := by
  rw [←extraWeight_formula k u q hq]
  let L:=seedDesc k n
  let R:=extraShapes u q
  have rn : R.Nodup := by
    unfold R extraShapes
    by_cases e : u=0
    · simp [e]
    · rw [ite_eq_right e]
      exact map_nodup_on _ _ (diagonalShapes_nodup _ _) (fun x _ y _ q=>(List.cons.inj q).2)
  have eq : (L.map (fun b=>cutExcess b u q))=L.map R.count := by
    apply List.map_congr_left
    intro b hb
    have hv := seedDesc_valid k n b hb
    rw [cutExcess_shape b hv.1 u q (by omega),List.Nodup.count rn]
  change (L.map _).sum=(R.map _).sum
  rw [eq,sum_counts_flip]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  obtain ⟨t,he,ht,hp,bs⟩ := extra_shape_facts u q b hb
  rw [fullWeight,ite_eq_left (show k≤b.sum by omega),show b.sum-k=n by omega]

end VincularFrontier
