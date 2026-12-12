import SortedLifts

namespace PoweredCatalan.CallanGrowth

theorem map_succ_pred_ordered (w : List Nat) (p : ∀ x∈w,0<x) :
    (((ordered w).map (fun x=>x-1)).map Nat.succ)=ordered w := by
  rw [List.map_map]
  have eq : (ordered w).map (Nat.succ ∘ (fun x=>x-1))=(ordered w).map id := by
    apply List.map_congr_left
    intro x hx
    have hx0 := p x ((ordered_mem x w).mp hx)
    change x-1+1=x
    omega
  rw [eq,List.map_id]

theorem filter_pred_append (w : List Nat) (n : Nat) (hb : ∀ x∈w,0<x ∧ x≤n) :
    ((((ordered w).map (fun x=>x-1))++[n]).filter (·!=n)) =
      ((ordered w).map (fun x=>x-1)) := by
  rw [List.filter_append]
  have eq : (((ordered w).map (fun x=>x-1)).filter (·!=n)) =
      ((ordered w).map (fun x=>x-1)) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hr := hb y ((ordered_mem y w).mp hy)
    have no : y-1≠n := by omega
    simp [no]
  simp [eq]

theorem upper_inverse_forest (R : List Nat) (U : Forest) (h : IsCallan R.length U)
    (nd : R.Nodup) (pos : ∀ x∈R,0<x) :
    (upperForest R U).relabel (fun y=>((ordered R).map (fun x=>x-1)).idxOf y+1)=U := by
  rw [upperForest,Forest.relabel_relabel]
  refine Eq.trans (Forest.relabel_congr _ id U ?_) (Forest.relabel_id U)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hx)
  have bound := List.mem_range.mp hj
  exact upper_inverse_label R (j+1) nd pos (by omega)

theorem lower_inverse_forest (L : List Nat) (n : Nat) (V : Forest)
    (h : IsCallan L.length V) (nd : L.Nodup) (bound : ∀ x∈L,0<x ∧ x≤n) :
    (V.relabel (liftLeft L n)).relabel (fun y=>(((ordered L).map (fun x=>x-1))++[n]).idxOf y)=V := by
  rw [Forest.relabel_relabel]
  refine Eq.trans (Forest.relabel_congr _ id V ?_) (Forest.relabel_id V)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hx)
  have b := List.mem_range.mp hj
  exact lower_inverse_label L n _ nd bound (by omega)

theorem sourceUnattach_psi_step (L R : List Nat) (n : Nat) (U V : Forest)
    (hU : IsCallan R.length U) (hV : IsCallan L.length V)
    (hL : L.Nodup) (hR : R.Nodup)
    (lb : ∀ x∈L,0<x ∧ x≤n) (rp : ∀ x∈R,0<x) :
    sourceUnattach (sourceAttach L n (upperForest R U) V) n =
      some (ordered L,V,ordered R,U) := by
  rw [sourceAttach_eq L n _ _ hV]
  unfold sourceUnattach
  rw [popLast_append]
  have ls := lastTree_sorted_labels L n V hV (fun x hx=>(lb x hx).2)
  have rs := upper_sorted_labels R U hU
  have uv := upper_inverse_forest R U hU hR rp
  have vv := lower_inverse_forest L n V hV hL lb
  simp only [lastTree,Tree.labels] at ls ⊢
  simp only [ls,rs,filter_pred_append L n lb,map_succ_pred_ordered L (fun x hx=>(lb x hx).1),
    map_succ_pred_ordered R rp,uv,vv]

theorem lambdaFuel_on_psiFuel (n : Nat) (p : List Nat)
    (fuel : p.length≤n) (norm : PermWord p) (avoid : ¬PoweredCatalan.Crossing.Occurs p) :
    lambdaFuel n (psiFuel n p)=p := by
  induction n generalizing p with
  | zero =>
    have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    rw [e]; rfl
  | succ n ih =>
    by_cases e : p=[]
    · rw [e]; rfl
    · have pn : 0<p.length := by cases p <;> simp_all
      let L := (sourceSplit p).1
      let R := (sourceSplit p).2
      have ep : p=L++1::R := sourceSplit_eq p (permWord_one norm pn)
      have nP : PermWord (L++1::R) := ep ▸ norm
      have avoidP : ¬PoweredCatalan.Crossing.Occurs (L++1::R) := ep ▸ avoid
      have nd := split_nodup L R nP
      have lbound : ∀ x∈L,0<x ∧ x≤p.length := by
        intro x hx
        have hh := split_bounds L R nP x (List.mem_append.mpr (Or.inl hx))
        rw [←ep] at hh; omega
      have rbound : ∀ x∈R,0<x := by
        intro x hx
        have hh := split_bounds L R nP x (List.mem_append.mpr (Or.inr hx))
        omega
      have pin (A : List Nat) (memA : ∀ x∈A,1<x) :
          ∀ j, j<A.length → 1<PoweredCatalan.Crossing.atD A j := by
        intro j hj
        have hx : PoweredCatalan.Crossing.atD A j=A[j] := by
          simp [PoweredCatalan.Crossing.atD,List.getElem?_eq_getElem hj]
        rw [hx]; exact memA _ (List.getElem_mem hj)
      have spl := PoweredCatalan.Crossing.occurs_split_min 1 L R
        (pin L (fun x hx=>(split_bounds L R nP x (List.mem_append.mpr (Or.inl hx))).1))
        (pin R (fun x hx=>(split_bounds L R nP x (List.mem_append.mpr (Or.inr hx))).1))
      have al : ¬PoweredCatalan.Crossing.Occurs (standard L) :=
        fun h=>avoidP (spl.mpr (Or.inl ((occurs_standard L).mp h)))
      have ar : ¬PoweredCatalan.Crossing.Occurs (standard R) :=
        fun h=>avoidP (spl.mpr (Or.inr (Or.inl ((occurs_standard R).mp h))))
      have lenLR : L.length+R.length+1=p.length := by rw [ep]; simp; omega
      have lenL : (standard L).length=L.length := by simp [standard_ranks]
      have lenR : (standard R).length=R.length := by simp [standard_ranks]
      let T := psiFuel n (standard R)
      let U := theta R.length T
      let V := psiFuel n (standard L)
      have hT : IsCallan R.length T := by
        simpa only [lenR] using (psiFuel_spec n (standard R) (by rw [lenR]; omega)
          (permWord_standard R nd.2) ar).callan
      have hV : IsCallan L.length V := by
        simpa only [lenL] using (psiFuel_spec n (standard L) (by rw [lenL]; omega)
          (permWord_standard L nd.1) al).callan
      have hU : IsCallan R.length U := (theta_structure R.length T hT).1
      have eqF : psiFuel (n+1) p=sourceAttach L p.length (upperForest R U) V := by
        rw [unfold_psiFuel n p e]
      have num : (psiFuel (n+1) p).labels.length=p.length := by
        have hs := (psiFuel_spec (n+1) p fuel norm avoid).callan.1.length_eq
        simpa using hs
      have inv := sourceUnattach_psi_step L R p.length U V hU hV nd.1 nd.2 lbound rbound
      have rl : lambdaFuel n V=standard L := ih (standard L) (by rw [lenL]; omega)
        (permWord_standard L nd.1) al
      have rr : lambdaFuel n T=standard R := ih (standard R) (by rw [lenR]; omega)
        (permWord_standard R nd.2) ar
      have ph : phi R.length U=T := phi_theta R.length T hT
      rw [lambdaFuel,num,eqF,inv]
      simp only [ordered_length,ph,rl,rr,liftRanks_ordered_standard,List.append_assoc]
      exact ep.symm

theorem lambda_psi (p : List Nat) (norm : PermWord p)
    (avoid : ¬PoweredCatalan.Crossing.Occurs p) : lambda (psi p)=p := by
  have h := (psi_spec p norm avoid).callan.1.length_eq
  have nn : (psi p).labels.length=p.length := by simpa using h
  unfold lambda
  rw [nn]
  exact lambdaFuel_on_psiFuel p.length p (Nat.le_refl _) norm avoid

end PoweredCatalan.CallanGrowth
