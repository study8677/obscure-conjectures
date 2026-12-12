import ThetaExpansion

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.InversionGrowth

theorem callan_zero_nil {f : Forest} (h : IsCallan 0 f) : f=.nil := by
  cases f with
  | nil => rfl
  | cons a t =>
    cases a with
    | node x C =>
      have hm : x ∈ (Forest.cons (.node x C) t).labels := by simp [Forest.labels,Tree.labels]
      have hbad := h.1.mem_iff.mp hm
      simp at hbad

theorem theta_structure (n : Nat) (f : Forest) (h : IsCallan n f) :
    IsCallan n (theta n f) ∧
      (theta n f).len=f.len ∧ (FirstOne (theta n f) ↔ TopRoot n f) := by
  classical
  induction n generalizing f with
  | zero =>
    obtain rfl := callan_zero_nil h
    refine ⟨h,rfl,?_⟩
    constructor
    · rintro ⟨R,e⟩; cases e
    · rintro ⟨L,e⟩
      have hb := congrArg Forest.len e
      simp [Forest.len] at hb
  | succ n ih =>
    by_cases high : TopRoot (n+1) f
    · obtain ⟨L,rfl⟩ := high
      simp only [theta,popLast_append,ite_true]
      refine ⟨addLeaf_callan L (remove_top_leaf L h),by simp [addLeaf,Forest.len],?_⟩
      constructor
      · intro _; exact ⟨L,rfl⟩
      · intro _; exact ⟨L.shift,rfl⟩
    · rw [theta_other n f high]
      obtain ⟨L,C,R,hs⟩ := splitLabel_exists f 1 (callan_smallest_is_root_child h (by omega))
      have hf := splitLabel_sound f 1 L C R hs
      have hValid : IsCallan (n+1) (L.app (.cons (.node 1 C) R)) := hf ▸ h
      let Q:=contract L C R
      have hQ : IsCallan n Q := contract_callan L C R hValid
      obtain ⟨hu,hdegree,hfirst⟩ := ih Q hQ
      cases C with
      | nil =>
        have hl := leaf_one_first L R hValid
        subst L
        have qnt : ¬TopRoot n Q := by
          intro he
          apply high
          rw [hf]
          exact prepended_top_forward n R hValid he
        have npos : 0<n := by
          by_cases hn : n=0
          · subst n
            have hh := callan_zero_nil hQ
            have he := contract_rebuild_leaf R hValid
            change addLeaf Q = .cons (.node 1 .nil) R at he
            rw [hh] at he
            have z : TopRoot 1 f := ⟨.nil, hf.trans he.symm⟩
            exact False.elim (high z)
          · omega
        cases n with
        | zero => omega
        | succ n =>
          obtain ⟨A,B,D,ho⟩ := Forest.split_root (theta (n+1) Q) 1
            (callan_smallest_is_root_child hu (by omega))
          have bNon : B≠.nil := by
            intro hB
            subst B
            have huu : IsCallan (n+1) (A.app (.cons (.node 1 .nil) D)) := ho ▸ hu
            have ha0 := leaf_one_first A D huu
            subst A
            have one : FirstOne (theta (n+1) Q) := ⟨D,ho⟩
            exact qnt (hfirst.mp one)
          obtain ⟨hv,hdeg,_,hn⟩ := thetaRotate_local _ _ _ _ ho bNon hu
          simp only [thetaBody,hs]
          change IsCallan (n+2) (thetaRotate (theta (n+1) Q)) ∧
            (thetaRotate (theta (n+1) Q)).len=f.len ∧
            (FirstOne (thetaRotate (theta (n+1) Q)) ↔ TopRoot (n+2) f)
          refine ⟨hv,?_,⟨fun u => False.elim (hn u),fun u => False.elim (high u)⟩⟩
          rw [hdeg,hdegree,hf]
          simp [Q,contract,Forest.app,Forest.len]
      | cons a C =>
        let V := Forest.cons a C
        have cpos : 0<V.len := by simp [V,Forest.len]
        have hql : Q.len=L.len+V.len+R.len := contract_len L V R
        have enough : L.len+V.len≤(theta n Q).len := by
          rw [hdegree,hql]
          omega
        have hv := addInternal_callan _ hu L.len V.len enough cpos
        simp only [thetaBody,hs]
        change IsCallan (n+1) (addInternal (theta n Q) L.len V.len) ∧
          (addInternal (theta n Q) L.len V.len).len=f.len ∧
          (FirstOne (addInternal (theta n Q) L.len V.len) ↔ TopRoot (n+1) f)
        refine ⟨hv,?_,?_⟩
        · rw [addInternal_len _ _ _ enough,hdegree,hql,hf,Forest.len_app]
          change L.len + V.len + R.len - V.len + 1 = L.len + (R.len+1)
          omega
        · constructor
          · intro e
            have hole := (firstOne_iff_small_leaf hv).mp e
            rw [addInternal_leaves _ _ _ enough cpos] at hole
            obtain ⟨x,hx,x1⟩ := List.mem_map.mp hole
            have hh := labels_positive hu x (Forest.leaf_mem_labels _ _ hx)
            omega
          · intro e; exact False.elim (high e)

end PoweredCatalan.CallanGrowth
