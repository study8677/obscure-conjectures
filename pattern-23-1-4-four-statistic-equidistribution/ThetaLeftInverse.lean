import ThetaLeaves

namespace PoweredCatalan.CallanGrowth

theorem phi_other (n : Nat) (f : Forest) (no : ¬FirstOne f) :
    phi (n+1) f=phiBody (phi n) f := by
  cases f with
  | nil => rfl
  | cons a t =>
    cases a with
    | node x c =>
      cases c with
      | nil =>
        by_cases e : x=1
        · subst x; exact False.elim (no ⟨t,rfl⟩)
        · cases x with
          | zero => rfl
          | succ x =>
            cases x with
            | zero => exact False.elim (e rfl)
            | succ x => rfl
      | cons a c =>
        cases x with
        | zero => rfl
        | succ x => cases x <;> rfl

theorem contract_add_internal {n : Nat} (f : Forest) (i c : Nat)
    (_h : IsCallan n f) :
    contract (f.shift.take i) ((f.shift.drop i).take c) ((f.shift.drop i).drop c)=f := by
  unfold contract
  rw [Forest.take_drop,Forest.take_drop,Forest.unshift_shift]

theorem top_root_empty_path {n : Nat} {f : Forest} (h : TopRoot n f) : f.rpath=[] := by
  obtain ⟨L,rfl⟩ := h
  rw [Forest.rpath_app_nonempty _ _ (by intro e; cases e)]
  rfl

theorem contract_top_R_nil {n : Nat} (L C R : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R)))
    (no : ¬TopRoot (n+1) (L.app (.cons (.node 1 C) R)))
    (top : TopRoot n (contract L C R)) : R=.nil := by
  by_cases hr : R=.nil
  · exact hr
  · have p := top_root_empty_path top
    simp only [contract,Forest.rpath_relabel] at p
    rw [← Forest.app_assoc,Forest.rpath_app_nonempty _ _ hr] at p
    have rq : R.rpath=[] := List.map_eq_nil_iff.mp p
    have eq : (L.app (.cons (.node 1 C) R)).rpath=R.rpath := by
      rw [Forest.rpath_app_nonempty L _ (by intro h; cases h)]
      cases R with
      | nil => contradiction
      | cons a t => rfl
    exact False.elim ((rpath_nonempty_of_notTop h no) (eq.trans rq))

theorem Forest.roots_app (f g : Forest) : (f.app g).roots=f.roots++g.roots := by
  cases f with
  | nil => rfl
  | cons a t =>
    cases a with
    | node x C => simp [Forest.app,Forest.roots,Forest.roots_app t g]
termination_by structural f

theorem phi_after_theta_case3 {n : Nat} (u L C R original : Forest)
    (hu : u=L.app (.cons (.node 1 C) R)) (hc : C≠.nil)
    (valid : IsCallan (n+1) u)
    (back : phi (n+1) u=original) :
    phi (n+2) (thetaRotate u)=addLeaf original := by
  obtain ⟨P,X,V,Y,S,es,pro,_,_⟩ := expanded_shape u L C R hu hc valid
  have hs : Forest.cons (.node 2 .nil) (u.relabel bumpAfterOne) = rotateBefore P X V Y S := es
  have rot := thetaRotate_eq u P X V Y S hs pro
  obtain ⟨_,_,hleaf,no⟩ := thetaRotate_local u L C R hu hc valid
  have pre : 1∉P.roots := fun hh => pro (by
    rw [Forest.roots_app]; exact List.mem_append.mpr (Or.inl hh))
  rw [phi_other (n+1) _ no]
  have hd : (thetaRotate u).leaves.head?=some 2 := by rw [hleaf]; rfl
  have split : (thetaRotate u).splitLabel 1=some (P,.cons X V,.cons Y S) := by
    rw [rot,rotateAfter,splitLabel_append_at _ _ _ _ pre]
  have undo : undoLocalRotation (thetaRotate u)=rotateBefore P X V Y S := by
    rw [rot,undo_rotation_eq P X V Y S pre]
  simp only [phiBody,split,hd,undo,← hs,bump_drop u (labels_positive valid),back]

theorem phiBody_case2_eq (go : Forest → Forest) (f L C R : Forest)
    (hs : f.splitLabel 1=some (L,C,R))
    (normal : ¬(f.leaves.head?=some 2 ∧ R≠.nil)) :
    phiBody go f=addInternal (go (contract L C R)) L.len C.len := by
  unfold phiBody
  rw [hs]
  cases hh : f.leaves.head? with
  | none => rfl
  | some x =>
    cases x with
    | zero => rfl
    | succ x =>
      cases x with
      | zero => rfl
      | succ x =>
        cases x with
        | zero =>
          have hr : R=.nil := by
            by_cases h : R=.nil
            · exact h
            · exact False.elim (normal ⟨hh,h⟩)
          rw [hr]
          rfl
        | succ _ => rfl

theorem phi_theta (n : Nat) (f : Forest) (h : IsCallan n f) :
    phi n (theta n f)=f := by
  classical
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    by_cases high : TopRoot (n+1) f
    · obtain ⟨L,rfl⟩ := high
      simp only [theta,popLast_append,ite_true]
      change (L.shift.relabel (fun x=>x-1)).app (.cons (.node (n+1) .nil) .nil) = _
      rw [Forest.unshift_shift]
    · rw [theta_other n f high]
      obtain ⟨L,C,R,hs⟩ := splitLabel_exists f 1 (callan_smallest_is_root_child h (by omega))
      have eqF := splitLabel_sound f 1 L C R hs
      have hv : IsCallan (n+1) (L.app (.cons (.node 1 C) R)) := eqF ▸ h
      have noT : ¬TopRoot (n+1) (L.app (.cons (.node 1 C) R)) := fun e => high (eqF.symm ▸ e)
      let Q := contract L C R
      have hQ : IsCallan n Q := contract_callan L C R hv
      have back := ih Q hQ
      have hu := theta_structure n Q hQ
      have outer := theta_structure (n+1) f h
      have no : ¬FirstOne (theta (n+1) f) := fun e => high (outer.2.2.mp e)
      rw [theta_other n f high] at no
      cases C with
      | nil =>
        have heL := leaf_one_first L R hv
        subst L
        have qnt : ¬TopRoot n Q := fun he => high (eqF.symm ▸ prepended_top_forward n R hv he)
        have nz : n≠0 := by
          intro z
          subst n
          have hnil := callan_zero_nil hQ
          have hr := contract_rebuild_leaf R hv
          change addLeaf Q=.cons (.node 1 .nil) R at hr
          rw [hnil] at hr
          exact high ⟨.nil,eqF.trans hr.symm⟩
        cases n with
        | zero => contradiction
        | succ n =>
          obtain ⟨A,B,D,sp⟩ := Forest.split_root (theta (n+1) Q) 1
            (callan_smallest_is_root_child hu.1 (by omega))
          have nb : B≠.nil := by
            intro hb
            subst B
            have valid := sp ▸ hu.1
            have ha := leaf_one_first A D valid
            subst A
            exact qnt (hu.2.2.mp ⟨D,sp⟩)
          simp only [thetaBody,hs]
          exact (phi_after_theta_case3 _ A B D Q sp nb hu.1 back).trans
            ((contract_rebuild_leaf R hv).trans eqF.symm)
      | cons a C =>
        let V := Forest.cons a C
        let U := theta n Q
        let E := addInternal U L.len V.len
        have hlen : U.len=L.len+V.len+R.len := hu.2.1.trans (contract_len L V R)
        have npos : 0<n := by
          by_cases z : n=0
          · subst n
            have hnil := callan_zero_nil hQ
            have hi := contract_len L V R
            change Q.len=L.len+V.len+R.len at hi
            simp only [hnil,Forest.len,V] at hi
            omega
          · omega
        have sufficient : L.len+V.len≤U.len := by omega
        have cpos : 0<V.len := by simp [V,Forest.len]
        have eEq : thetaBody (theta n) f=E := by simp [thetaBody,hs,E,U,V,Q]
        rw [eEq]
        rw [eEq] at no
        rw [phi_other n E no]
        have spl := addInternal_split_one U L.len V.len (labels_positive hu.1)
        have norm : ¬(E.leaves.head?=some 2 ∧ (U.shift.drop L.len |>.drop V.len)≠.nil) := by
          rintro ⟨e2,non⟩
          have m : 2∈E.leaves := by
            cases he : E.leaves with
            | nil => simp [he] at e2
            | cons x t => simp [he] at e2; simp [e2]
          have ell : 1∈U.leaves := by
            change 2∈(addInternal U L.len V.len).leaves at m
            rw [addInternal_leaves _ _ _ sufficient cpos] at m
            obtain ⟨x,hx,e⟩ := List.mem_map.mp m
            have h1 : x=1 := by omega
            simpa [h1] using hx
          have one : FirstOne U := by
            cases n with
            | zero => omega
            | succ n => exact firstOne_of_small_leaf hu.1 ell
          have to := hu.2.2.mp one
          have rem := contract_top_R_nil L V R hv noT to
          apply non
          apply (Forest.len_eq_zero _).mp
          simp [hlen,rem,Forest.len]
        rw [phiBody_case2_eq _ _ _ _ _ spl norm,
          contract_add_internal U L.len V.len hu.1,back,
          Forest.len_take,Forest.shift_len, Nat.min_eq_left (show L.len≤U.len by omega),
          Forest.len_take,Forest.len_drop,Forest.shift_len,
          Nat.min_eq_left (show V.len≤U.len-L.len by omega)]
        exact (contract_rebuild_internal L V R hv).trans eqF.symm

end PoweredCatalan.CallanGrowth
