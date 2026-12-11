import AWGNConvexSparseSupport
import AWGNSingletonDeletionGeometry
import AWGNGeneralHalfspaceProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_nonpos finSum_nonneg finSum_scale dot_comm)
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem real_list_sum_add {α : Type} (L : List α) (f g : α→R) :
    realListSum L (fun i=>f i+g i)=realListSum L f+realListSum L g := by
  simp only [realListSum]
  exact (PlanarAux.planar_fold_add L f g).symm

theorem real_list_sum_mono {α : Type} (L : List α) (f g : α→R) (H : ∀ i∈L,f i≤g i) :
    realListSum L f≤realListSum L g := by
  rw [real_list_sum_by_get,real_list_sum_by_get]
  exact AwgnFieldProjection.finSum_le _ _ (fun j=>H _ (L.get_mem j))

theorem real_list_sum_append {α : Type} (L M : List α) (f : α→R) :
    realListSum (L++M) f=realListSum L f+realListSum M f := by
  induction L with
  | nil => simp [realListSum,AwgnFieldToolkit.zero_add]
  | cons i L ih =>
    change f i+realListSum (L++M) f=(f i+realListSum L f)+realListSum M f
    rw [ih]
    grind only

theorem sparse_zero_support_star {α : Type} {d : Nat}
    (z : α→Fin d→R) (S D : List α) (w : α→R)
    (mass : realListSum S w=1) (w0 : ∀ i∈S,0≤w i)
    (zero : ∀ j,realListSum S (fun i=>w i*z i j)=0) :
    ∃ i∈S,0≤realListSum D (fun j=>dot (z i) (z j)) := by
  let f := fun i=>realListSum D (fun j=>dot (z i) (z j))
  have r j : realListSum S (fun i=>w i*dot (z i) (z j))=0 := by
    rw [real_list_sum_by_get]
    let E := fun i : Fin S.length=>z (S.get i)
    let v := fun i : Fin S.length=>w (S.get i)
    have ev : coordinates E v=fun _=>0 := by
      funext k
      have h := zero k
      rwa [real_list_sum_by_get] at h
    have H := AwgnFieldProjection.dot_coordinates E v (z j)
    rw [ev,AwgnFieldProjection.dot_zero_right] at H
    simp only [E,v,dot_comm (z j)] at H
    exact H.symm
  have balances : realListSum S (fun i=>w i*f i)=0 := by
    dsimp [f]
    induction D with
    | nil =>
      change realListSum S (fun i=>w i*0)=0
      rw [real_list_sum_by_get]
      simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    | cons j D ih =>
      have M : (fun i=>w i*realListSum (j::D) (fun v=>dot (z i) (z v)))=
          (fun i=>w i*dot (z i) (z j)+w i*realListSum D (fun v=>dot (z i) (z v))) := by
        funext i
        change w i*(dot (z i) (z j)+realListSum D (fun v=>dot (z i) (z v)))=_
        grind only
      rw [M,real_list_sum_add,r,ih,AwgnFieldToolkit.zero_add]
  by_cases h : ∃ i∈S,0≤f i
  · exact h
  · exfalso
    rw [real_list_sum_by_get] at mass balances
    have I : ∃ j : Fin S.length,0<w (S.get j) := by
      by_cases h' : ∃ j : Fin S.length,0<w (S.get j)
      · exact h'
      · have K := finSum_nonpos (fun j=>w (S.get j)) (fun j=>by
          have p : ¬0<w (S.get j) := fun p=>h' ⟨j,p⟩
          grind only)
        rw [mass] at K
        grind only
    obtain ⟨i,ip⟩ := I
    have F j : 0< -f (S.get j) := by
      have N : ¬0≤f (S.get j) := fun N=>h ⟨S.get j,S.get_mem j,N⟩
      grind only
    have K := finite_sum_entry_le (fun j=>w (S.get j)*(-f (S.get j)))
      (fun j=>mul_nonneg (w0 _ (S.get_mem j)) (AwgnFieldToolkit.le_of_lt (F j))) i
    have E : (fun j=>w (S.get j)*(-f (S.get j)))=(fun j=>(-1:R)*(w (S.get j)*f (S.get j))) := by funext j;grind only
    rw [E,finSum_scale,balances,AwgnFieldToolkit.mul_zero] at K
    have T := mul_pos ip (F i)
    grind only

theorem extend_score_by_star {α : Type} (f : α→α→R) (x : α)
    (D L : List α) (P : List (α×α))
    (nd : D.Nodup) (hD : D⊆L) (hx : x∉L)
    (dup : NoMixedOrientation P) (ne : ∀ e∈P,e.1≠e.2)
    (mem : ∀ e∈P,e.1∈L ∧ e.2∈L)
    (sP : 0≤realListSum P (fun e=>f e.1 e.2)) (sD : 0≤realListSum D (f x)) :
    ∃ Q : List (α×α),Q.length=D.length+P.length ∧
      NoMixedOrientation Q ∧ (∀ e∈Q,e.1≠e.2) ∧
      (∀ e∈Q,e.1∈x::L ∧ e.2∈x::L) ∧ 0≤realListSum Q (fun e=>f e.1 e.2) := by
  let S := D.map (fun i=>(x,i))
  have Sno : NoMixedOrientation S := within_row_oriented x D nd (fun h=>hx (hD h))
  have one (e : α×α) (h : e∈S) : e.1=x ∧ e.2∈L := by
    obtain ⟨i,hi,E⟩ := List.mem_map.mp h
    subst e
    exact ⟨rfl,hD hi⟩
  refine ⟨S++P,by simp [S],oriented_pair_append _ _ Sno dup ?_,?_,?_,?_⟩
  · intro e he f hf
    have E := (one e he).1
    have F := mem f hf
    constructor
    · intro G
      have J := congrArg Prod.fst G
      exact hx (by rw [←E,J]; exact F.1)
    · intro G
      have J : e.1 = f.2 := congrArg Prod.fst G
      exact hx (by rw [←E,J]; exact F.2)
  · intro e h
    rcases List.mem_append.mp h with h|h
    · intro E
      have J := one e h
      exact hx (by rw [←J.1,E];exact J.2)
    · exact ne e h
  · intro e h
    rcases List.mem_append.mp h with h|h
    · have J := one e h
      exact ⟨List.mem_cons.mpr (Or.inl J.1),List.mem_cons.mpr (Or.inr J.2)⟩
    · have J := mem e h
      exact ⟨List.mem_cons.mpr (Or.inr J.1),List.mem_cons.mpr (Or.inr J.2)⟩
  · rw [real_list_sum_append]
    have E : realListSum S (fun e=>f e.1 e.2)=realListSum D (f x) := by
      simp only [S,realListSum,List.map_map,Function.comp_def]
    rw [E]
    grind only

theorem dimensional_pair_count_insert (n d z p : Nat) (hn : d+2≤n) (hz : n≤z+(d+1))
    (hp : ((n-1)-d)*(((n-1)-d)-1)≤2*p) : (n-d)*(n-d-1)≤2*(z+p) := by
  let u := (n-1)-d
  have e : n-d=u+1 := by dsimp [u];omega
  have ep : u=(u-1)+1 := by dsimp [u];omega
  have E : (u+1)*u=u*(u-1)+2*u := by
    calc
      (u+1)*u=u*u+u := by rw [Nat.add_mul,Nat.one_mul]
      _=u*((u-1)+1)+u := congrArg (fun x=>u*x+u) ep
      _=u*(u-1)+2*u := by rw [Nat.mul_add,Nat.mul_one];omega
  have T : u≤z := by dsimp [u];omega
  change u*(u-1)≤2*p at hp
  rw [e,Nat.add_sub_cancel,E]
  omega

/-- Every finite d-dimensional tuple admits at least choose(n-d,2)
distinct unordered pairs with nonnegative total product. -/
theorem all_dimensions_pair_selector {α : Type} {d : Nat}
    (z : α→Fin d→R) (L : List α) (hn : L.Nodup) :
    ∃ P : List (α×α), (L.length-d)*(L.length-d-1)≤2*P.length ∧
      NoMixedOrientation P ∧ (∀ e∈P,e.1≠e.2) ∧
      (∀ e∈P,e.1∈L ∧ e.2∈L) ∧ 0≤realListSum P (fun e=>dot (z e.1) (z e.2)) := by
  classical
  induction d using Nat.strongRecOn generalizing L with
  | ind d idim =>
    generalize hl : L.length=n
    induction n using Nat.strongRecOn generalizing L with
    | ind n ilen =>
      by_cases h : n≤d+1
      · refine ⟨[],?_,List.Pairwise.nil,by simp,by simp,AwgnFieldToolkit.le_refl⟩
        have E : n-d-1=0 := by omega
        simp [E]
      · have nlarge : d+2≤n := by omega
        have pos : 0<L.length := by omega
        let Y := fun i : Fin L.length=>z (L.get i)
        obtain ⟨w,hw,min⟩ := simplex_minimum_dot_self_exists Y ⟨0,pos⟩
        let p := coordinates Y w
        have hp : 0≤dot p p := AwgnFieldProjection.dot_self_nonneg _
        by_cases B : dot p p=0
        · have bz := AwgnFieldProjection.dot_self_eq_zero p B
          let W (i : α) := if h : ∃ j,L.get j=i then w (Classical.choose h) else 0
          have wg i : W (L.get i)=w i := by
            have e : ∃ j,L.get j=L.get i := ⟨i,rfl⟩
            simp only [W,dite_eq_left e]
            congr 1
            exact nodup_list_get_inj hn _ _ (Classical.choose_spec e)
          have W0 i (im : i∈L) : 0≤W i := by
            obtain ⟨t,ht⟩ := List.get_of_mem im
            rw [←ht,wg]
            exact hw.1 t
          have W1 : realListSum L W=1 := by rw [real_list_sum_by_get];simpa only [wg] using hw.2
          have WZ j : realListSum L (fun i=>W i*z i j)=(fun _ : Fin d=>(0:R)) j := by
            rw [real_list_sum_by_get]
            simpa only [wg,p,Y,coordinates] using bz j
          obtain ⟨S,sn,ss,sl,v,v0,vm,vz⟩ := convex_sparse_list_support z L hn W W0 W1 (fun _=>0) WZ
          let D := L.filter (fun i=>decide (i∉S))
          have dn : D.Nodup := hn.filter _
          have Dm : D⊆L := fun _ h=>(List.mem_filter.mp h).1
          have DS i (im : i∈D) : i∉S := of_decide_eq_true (List.mem_filter.mp im).2
          have len : L.length≤D.length+S.length := by
            let C := L.filter (fun i=> !(decide (i∉S)))
            have P := List.filter_append_perm (fun i=>decide (i∉S)) L
            have lenP : D.length+C.length=L.length := by simpa only [List.length_append] using P.length_eq
            have sub : C⊆S := by
              intro i im
              by_cases q : i∈S
              · exact q
              · have P := (List.mem_filter.mp im).2
                simp [q] at P
            have le := List.Nodup.length_le_of_subset (hn.filter _) sub
            change C.length≤S.length at le
            omega
          obtain ⟨i,im,star⟩ := sparse_zero_support_star z S D v vm v0 vz
          have il : i∈L := ss im
          have id' : i∉D := fun h=>DS i h im
          let M := L.erase i
          have ML : M.length=n-1 := by rw [List.length_erase_of_mem il,hl]
          have im' : i∉M := PlanarAux.planar_erase_not_mem L hn i
          have DM : D⊆M := by
            intro j jm
            have ji : j≠i := fun e=>id' (e ▸ jm)
            exact (List.mem_erase_of_ne ji).mpr (Dm jm)
          obtain ⟨P,count,dup,ne,mem,score⟩ := ilen (n-1) (by omega) M (hn.erase i) ML
          obtain ⟨Q,qL,qd,qn,qm,qs⟩ := extend_score_by_star (fun i j=>dot (z i) (z j)) i D M P dn DM im' dup ne mem score star
          have LP := List.perm_cons_erase il
          refine ⟨Q,?_,qd,qn,fun e em=>⟨LP.symm.subset (qm e em).1,LP.symm.subset (qm e em).2⟩,qs⟩
          rw [qL]
          exact dimensional_pair_count_insert n d D.length P.length nlarge (by omega) (by simpa only [ML] using count)
        · have pp : 0<dot p p := by grind only
          have hside i (im : i∈L) : 0≤dot p (z i) := by
            obtain ⟨j,hj⟩ := List.get_of_mem im
            have H := simplex_minimum_supporting_direction Y w hw min j
            change dot p p≤dot p (z (L.get j)) at H
            rw [hj] at H
            exact le_trans hp H
          cases d with
          | zero =>
            exfalso
            have P : dot p p=0 := AwgnFieldProjection.finSum_zero_size _
            exact B P
          | succ d =>
            obtain ⟨y,hy⟩ := halfspace_projection_dot_le z L p pp hside
            obtain ⟨P,N,dup,ne,mem,gs⟩ := idim d (by omega) y L hn
            refine ⟨P,?_,dup,ne,mem,le_trans gs (real_list_sum_mono P _ _ (fun e em=>hy _ (mem e em).1 _ (mem e em).2))⟩
            exact Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) N

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
