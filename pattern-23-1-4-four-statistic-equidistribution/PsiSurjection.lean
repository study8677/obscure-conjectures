import PsiRebuild

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.Crossing

theorem sourceSplit_exact (L R : List Nat) (h : 1∉L) :
    sourceSplit (L++1::R)=(L,R) := by
  unfold sourceSplit
  rw [List.idxOf_append,ite_eq_right h,List.idxOf_cons_self,Nat.zero_add]
  change ((L++1::R).take L.length,(L++1::R).drop (L.length+1))=(L,R)
  rw [List.take_left, ← List.drop_drop,List.drop_left,List.drop_succ_cons,List.drop_zero]

theorem crossBound_implies_not_crosses (L R : List Nat)
    (h : CrossBound L R) : ¬ Crosses L R := by
  rintro ⟨i,k,hi,hk,asc,lt⟩
  have ht : atD L (i+1)∈ascentTops L :=
    (ascentTops_mem_iff L _).mpr ⟨i,hi,asc,rfl⟩
  have hr : atD R k∈R := by simp [atD,List.getElem?_eq_getElem hk]
  have hlt := h _ ht _ hr
  omega

theorem lambdaFuel_spec (fuel n : Nat) (f : Forest) (hn : n≤fuel) (h : IsCallan n f) :
    let p:=lambdaFuel fuel f
    p.length=n ∧ PermWord p ∧ ¬Occurs p ∧ psiFuel fuel p=f := by
  induction fuel generalizing n f with
  | zero =>
    have he : n=0 := by omega
    subst n
    have hf := callan_zero_nil h
    subst f
    simp [lambdaFuel,PermWord,Occurs,psiFuel]
  | succ fuel ih =>
    cases n with
    | zero =>
      have hf := callan_zero_nil h
      subst f
      simp [lambdaFuel,sourceUnattach,Forest.popLast,PermWord,Occurs,psiFuel]
    | succ n =>
      obtain ⟨L,V,R,U,d⟩ := decode_step n f h
      let pL:=lambdaFuel fuel V
      let pR:=lambdaFuel fuel (phi R.length U)
      let l:=liftRanks L pL
      let r:=liftRanks R pR
      have uValid := phi_valid R.length U d.up
      have boundL : L.length≤fuel := by have he:=d.size; omega
      have boundR : R.length≤fuel := by have he:=d.size; omega
      obtain ⟨lLen,lNorm,lAvoid,lMap⟩ := ih L.length V boundL d.low
      obtain ⟨rLen,rNorm,rAvoid,rMap⟩ := ih R.length (phi R.length U) boundR uValid
      have lP : l.Perm L := liftRanks_perm L pL lNorm lLen
      have rP : r.Perm R := liftRanks_perm R pR rNorm rLen
      let p:=l++1::r
      have plen : p.length=n+1 := by
        dsimp [p]
        simp [lP.length_eq,rP.length_eq]
        have hh:=d.size; omega
      have lp : PermWord p := by
        have pp : p.Perm (L++1::R) := lP.append (rP.cons 1)
        unfold PermWord
        rw [pp.length_eq]
        exact pp.trans d.norm
      have allPos (a : Nat) (ha : a∈l++r) : 1<a := (split_bounds l r lp a ha).1
      have nL : l.Nodup := (split_nodup l r lp).1
      have nR : r.Nodup := (split_nodup l r lp).2
      have stdL : standard l=pL :=
        standard_liftRanks L pL lNorm lLen d.sortedL (lP.nodup_iff.mp nL)
      have stdR : standard r=pR :=
        standard_liftRanks R pR rNorm rLen d.sortedR (rP.nodup_iff.mp nR)
      have haL : ¬Occurs l := by
        intro ho; apply lAvoid
        change Occurs pL
        rw [←stdL]
        exact (occurs_standard l).mpr ho
      have haR : ¬Occurs r := by
        intro ho; apply rAvoid
        change Occurs pR
        rw [←stdR]
        exact (occurs_standard r).mpr ho
      have hV : IsCallan l.length V := lP.length_eq.symm ▸ d.low
      have hU : IsCallan r.length U := rP.length_eq.symm ▸ d.up
      have vLeaf : l≠[] → V.leaves.Perm
          (((ascentTops (standard l)).map (fun x=>x-1))++[l.length]) := by
        intro hl
        have ll : pL≠[] := by
          intro hnil
          have h1 : l=[] := by simp [l,liftRanks,hnil]
          exact hl h1
        have spec := psiFuel_spec fuel pL (by rw [lLen]; exact boundL) lNorm lAvoid
        have result := spec.leaves ll
        rw [lMap] at result
        have len0 : pL.length=L.length := lLen
        simpa only [stdL,lP.length_eq,len0] using result
      have rf := d.rebuild l r lP rP
      have ha := sourceAttach_cross_reverse l r (n+1) U V lp hU hV vLeaf (rf.symm ▸ h)
      have pin (w : List Nat) (h0 : ∀ x∈w,1<x) : ∀ i<w.length,1<atD w i := by
        intro i hi
        have he : atD w i=w[i] := by simp [atD,List.getElem?_eq_getElem hi]
        rw [he]
        exact h0 _ (List.getElem_mem hi)
      have Avoid : ¬Occurs p := by
        have sp := occurs_split_min 1 l r
          (pin l (fun x hx=>allPos x (List.mem_append.mpr (Or.inl hx))))
          (pin r (fun x hx=>allPos x (List.mem_append.mpr (Or.inr hx))))
        intro ho
        rcases sp.mp ho with he|he|he
        · exact haL he
        · exact haR he
        · exact crossBound_implies_not_crosses l r ha he
      have un : lambdaFuel (fuel+1) f=p := by
        have size := h.1.length_eq
        simp only [List.length_map,List.length_range] at size
        simp only [lambdaFuel,size,d.read,p,l,r,pL,pR,List.append_assoc,List.singleton_append]
      rw [un]
      refine ⟨plen,lp,Avoid,?_⟩
      have pne : p≠[] := by intro e; simp [e] at plen
      have lNot : 1∉l := fun hb => by have h1 := allPos 1 (List.mem_append.mpr (Or.inl hb)); omega
      rw [unfold_psiFuel fuel p pne]
      have sp : sourceSplit p=(l,r) := sourceSplit_exact l r lNot
      simp only [sp]
      rw [stdL,stdR,lMap,rMap,rP.length_eq,theta_phi R.length U d.up,plen]
      exact rf

theorem psi_lambda (n : Nat) (f : Forest) (h : IsCallan n f) :
    psi (lambda f)=f := by
  have e := h.1.length_eq
  simp only [List.length_map,List.length_range] at e
  have hs := lambdaFuel_spec n n f (Nat.le_refl _) h
  unfold lambda psi
  rw [e,hs.1]
  exact hs.2.2.2

theorem lambda_valid (n : Nat) (f : Forest) (h : IsCallan n f) :
    (lambda f).length=n ∧ PermWord (lambda f) ∧ ¬Occurs (lambda f) := by
  have e := h.1.length_eq
  simp only [List.length_map,List.length_range] at e
  unfold lambda
  rw [e]
  obtain ⟨hl,hp,ha,_⟩ := lambdaFuel_spec n n f (Nat.le_refl _) h
  exact ⟨hl,hp,ha⟩

end PoweredCatalan.CallanGrowth
