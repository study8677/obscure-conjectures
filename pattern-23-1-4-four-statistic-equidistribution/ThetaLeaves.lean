import ThetaParent

namespace PoweredCatalan.CallanGrowth

theorem lifted_filter_pred (n : Nat) (xs : List Nat) (pos : ∀ x∈xs,0<x) :
    (((xs.map (fun x=>x-1)).filter (· != n)).map Nat.succ) =
      (xs.filter (· != n+1)) := by
  rw [List.filter_map,List.map_map]
  have hh : xs.filter ((· != n) ∘ (fun x=>x-1)) = xs.filter (· != n+1) := by
    apply List.filter_congr
    intro x hx
    have px := pos x hx
    change ((x-1) != n) = (x != n+1)
    have eq : (x-1=n ↔ x=n+1) := by omega
    change (!(x-1==n)) = (!(x==n+1))
    congr 1
    exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using eq)
  rw [hh]
  have mapId : ((xs.filter (· != n+1)).map (Nat.succ ∘ (fun x=>x-1))) =
      ((xs.filter (· != n+1)).map id) := by
    apply List.map_congr_left
    intro x hx
    have hp := pos x (List.mem_filter.mp hx).1
    simp only [Function.comp_apply,id_eq]
    omega
  rw [mapId,List.map_id]

theorem contract_internal_leaves (L C R : Forest) (hc : C≠.nil) :
    (contract L C R).leaves=((L.app (.cons (.node 1 C) R)).leaves.map (fun x=>x-1)) := by
  rw [contract,Forest.leaves_relabel]
  cases C with
  | nil => contradiction
  | cons a C => simp [Forest.leaves,Tree.leaves,List.append_assoc]

theorem theta_leaf_set (n : Nat) (f : Forest) (h : IsCallan n f) :
    (theta n f).leaves.Perm
      (if n=0 then [] else parentPlus f :: ((f.leaves.filter (·!=n)).map Nat.succ)) := by
  classical
  induction n generalizing f with
  | zero =>
    have he := callan_zero_nil h
    subst f
    simp [theta,Forest.leaves]
  | succ n ih =>
    simp only [Nat.succ_ne_zero,ite_false]
    by_cases high : TopRoot (n+1) f
    · have pa := parent_plus_top high
      obtain ⟨L,rfl⟩ := high
      simp only [theta,popLast_append,ite_true]
      have hL := remove_top_leaf L h
      have filt : L.leaves.filter (·!=n+1) = L.leaves := by
        apply List.filter_eq_self.mpr
        intro x hx
        have ha := Forest.leaf_mem_labels L x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (hL.1.mem_iff.mp ha)
        have hj' := List.mem_range.mp hj
        simp
        omega
      simp [pa,addLeaf,Tree.leaves,Forest.leaves,Forest.shift_leaves,List.filter_append,filt]
    · rw [theta_other n f high]
      obtain ⟨L,C,R,hs⟩ := splitLabel_exists f 1 (callan_smallest_is_root_child h (by omega))
      have eqF := splitLabel_sound f 1 L C R hs
      have hv : IsCallan (n+1) (L.app (.cons (.node 1 C) R)) := eqF ▸ h
      have nTop : ¬TopRoot (n+1) (L.app (.cons (.node 1 C) R)) := fun hh => high (eqF.symm ▸ hh)
      let Q:=contract L C R
      have hQ : IsCallan n Q := contract_callan L C R hv
      have npos : 0<n := by
        by_cases z : n=0
        · subst n
          have hnil := callan_zero_nil hQ
          have hc0 : L.len+C.len+R.len=0 := by
            have he := contract_len L C R
            change Q.len=L.len+C.len+R.len at he
            simp [hnil,Forest.len] at he
            exact he.symm
          have hL : L=.nil := (Forest.len_eq_zero L).mp (by omega)
          have hC : C=.nil := (Forest.len_eq_zero C).mp (by omega)
          have hR : R=.nil := (Forest.len_eq_zero R).mp (by omega)
          exact False.elim (high ⟨.nil,by simp [eqF,hL,hC,hR,Forest.app]⟩)
        · omega
      have nz : n≠0 := by omega
      have hlower := ih Q hQ
      simp only [nz,ite_false] at hlower
      have lifted := hlower.map Nat.succ
      simp only [List.map_cons] at lifted
      have th := theta_structure n Q hQ
      have fpositive : ∀ x∈f.leaves,0<x :=
        fun x hx => labels_positive h x (Forest.leaf_mem_labels _ _ hx)
      cases C with
      | nil =>
        have hl := leaf_one_first L R hv
        subst L
        have qnt : ¬TopRoot n Q := fun he => high (eqF.symm ▸ prepended_top_forward n R hv he)
        have pa := parent_contract_first_leaf R hv nTop
        change (parentPlus Q).succ=parentPlus (Forest.cons (.node 1 .nil) R) at pa
        have qp : Q.leaves=R.leaves.map (fun x=>x-1) := by simp [Q,contract,Forest.app,Forest.leaves_relabel]
        have rpos : ∀ x∈R.leaves,0<x := fun x hx => fpositive x (by simp [eqF,Forest.app,Forest.leaves,Tree.leaves,hx])
        cases n with
        | zero => omega
        | succ n =>
          obtain ⟨A,B,D,hr⟩ := Forest.split_root (theta (n+1) Q) 1
            (callan_smallest_is_root_child th.1 (by omega))
          have notB : B≠.nil := by
            intro hb
            subst B
            have valid := hr ▸ th.1
            have hA := leaf_one_first A D valid
            subst A
            exact qnt (th.2.2.mp ⟨D,hr⟩)
          have hrot := (thetaRotate_local _ A B D hr notB th.1).2.2.1
          simp only [thetaBody,hs]
          change (thetaRotate (theta (n+1) Q)).leaves.Perm
            (parentPlus f :: ((f.leaves.filter (·!=(n+2))).map Nat.succ))
          rw [hrot]
          rw [qp,lifted_filter_pred (n+1) R.leaves rpos,pa] at lifted
          have l := lifted.cons 2
          refine l.trans ?_
          simpa [eqF,Forest.app,Forest.leaves,Tree.leaves] using
            (List.Perm.swap (parentPlus (Forest.cons (.node 1 .nil) R)) 2
              ((R.leaves.filter (·!=(n+2))).map Nat.succ))
      | cons a C =>
        let V:=Forest.cons a C
        have nn : V≠.nil := by simp [V]
        have pa := parent_contract_internal L V R nn hv nTop
        change (parentPlus Q).succ=parentPlus (L.app (.cons (.node 1 V) R)) at pa
        have hq := contract_internal_leaves L V R nn
        change Q.leaves=(L.app (.cons (.node 1 V) R)).leaves.map (fun x=>x-1) at hq
        rw [← eqF] at hq pa
        rw [hq,lifted_filter_pred n f.leaves fpositive,pa] at lifted
        have hpos : 0<V.len := by simp [V,Forest.len]
        have enough : L.len+V.len≤(theta n Q).len := by
          rw [th.2.1]
          have eq : Q.len=L.len+V.len+R.len := contract_len L V R
          omega
        simp only [thetaBody,hs]
        change (addInternal (theta n Q) L.len V.len).leaves.Perm _
        rw [addInternal_leaves _ _ _ enough hpos]
        exact lifted

end PoweredCatalan.CallanGrowth
