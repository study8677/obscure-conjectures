import AWGNActualCentroidDecomposition

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem partition_by_bool_perm {a : Type} (f : a→Bool) (L : List a) :
    L.Perm (L.filter f++L.filter (fun i=> !(f i))) := by
  induction L with
  | nil => exact List.Perm.nil
  | cons a L ih =>
    cases H : f a
    · simp only [List.filter_cons,H,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
      exact (List.Perm.cons _ ih).trans List.perm_middle.symm
    · simp only [List.filter_cons,H,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,List.cons_append]
      exact List.Perm.cons _ ih

theorem choose_one_maximum {a : Type} (u : a→R) (L : List a) (hL : L≠[]) :
    ∃ a' T,L.Perm (a'::T) ∧ ∀ b∈T,u b≤u a' := by
  induction L with
  | nil => exact False.elim (hL rfl)
  | cons a L ih =>
    by_cases H : L=[]
    · subst L
      exact ⟨a,[],List.Perm.refl _,by simp⟩
    · obtain ⟨b,T,hT,hb⟩ := ih H
      by_cases E : u b≤u a
      · refine ⟨a,b::T,List.Perm.cons _ hT,fun c hc=>?_⟩
        rcases List.mem_cons.mp hc with e|e
        · simpa only [e] using E
        · exact AwgnFieldToolkit.le_trans (hb c e) E
      · refine ⟨b,a::T,(List.Perm.cons _ hT).trans (List.Perm.swap _ _ _),fun c hc=>?_⟩
        rcases List.mem_cons.mp hc with e|e
        · rw [e]
          grind
        · exact hb c e

def listCart {a b : Type} (L : List a) (M : List b) : List (a×b) :=
  L.flatMap (fun i=>M.map (fun j=>(i,j)))

def withinList {a : Type} : List a→List (a×a)
  | [] => []
  | i::L => L.map (fun j=>(i,j))++withinList L

def keptWithMaxima {a : Type} (p q : a) (P Q : List a) : List (a×a) :=
  withinList (p::P)++withinList (q::Q)++listCart P Q

theorem list_cart_length {a b : Type} (L : List a) (M : List b) :
    (listCart L M).length=L.length*M.length := by
  induction L with
  | nil => simp [listCart]
  | cons i L ih =>
    simp [listCart,List.flatMap_cons,List.length_append,List.length_map,
      show (L.flatMap (fun i=>M.map (fun j=>(i,j)))).length=L.length*M.length from ih,
      Nat.succ_mul,Nat.add_comm]

theorem within_list_count {a : Type} (L : List a) :
    2*(withinList L).length+L.length=L.length*L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [withinList,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,Nat.mul_succ]
    omega

theorem kept_with_maxima_count {a : Type} (p q : a) (P Q : List a) :
    2*(keptWithMaxima p q P Q).length+(P.length+Q.length+1)=
      (P.length+Q.length+1)*(P.length+Q.length+1) := by
  have hP := within_list_count (p::P)
  have hQ := within_list_count (q::Q)
  simp only [keptWithMaxima,List.length_append,list_cart_length,List.length_cons] at *
  grind

noncomputable def pairScore {a : Type} (u : a→R) (L : List (a×a)) : R :=
  (L.map (fun e=>u e.1*u e.2)).foldr (·+·) 0

theorem real_mass_append {a : Type} (L M : List a) (u : a→R) :
    mass ((L++M).map u)=mass (L.map u)+mass (M.map u) := by
  unfold mass
  rw [List.map_append,fold_add_append_real]

theorem within_pair_score {a : Type} (u : a→R) (L : List a) :
    pairScore u (withinList L)=pairs (L.map u) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have E : ∀ xs:List a,
        ((xs.map (fun b=>u i*u b)).foldr (·+·) 0)=u i*mass (xs.map u) := by
      intro xs
      induction xs with
      | nil => simp [mass,AwgnFieldToolkit.mul_zero]
      | cons b xs ih =>
        simp only [List.map_cons,List.foldr_cons,ih,mass]
        grind
    unfold pairScore at ih ⊢
    simp only [withinList,List.map_append,List.map_map,Function.comp_def,fold_add_append_real,
      E,ih,List.map_cons,pairs]
    
theorem pairScore_append {a : Type} (u : a→R) (L M : List (a×a)) :
    pairScore u (L++M)=pairScore u L+pairScore u M := by
  unfold pairScore
  rw [List.map_append,fold_add_append_real]

theorem pairScore_list_cart {a : Type} (u : a→R) (L M : List a) :
    pairScore u (listCart L M)=mass (L.map u)*mass (M.map u) := by
  have oneRow (i : a) : pairScore u (M.map (fun j=>(i,j)))=u i*mass (M.map u) := by
    unfold pairScore mass
    rw [List.map_map]
    induction M with
    | nil => simp [AwgnFieldToolkit.mul_zero]
    | cons j M ih =>
      simp only [List.map_cons,List.foldr_cons,Function.comp_def] at *
      grind
  induction L with
  | nil => simp [pairScore,listCart,mass,AwgnFieldToolkit.zero_mul]
  | cons i L ih =>
    change pairScore u (M.map (fun j=>(i,j))++listCart L M)=_
    rw [pairScore_append,oneRow,ih]
    simp only [mass,List.map_cons,List.foldr_cons]
    grind

theorem pairScore_neg {a : Type} (u : a→R) (L : List (a×a)) :
    pairScore u L=pairScore (fun i=> -u i) L := by
  unfold pairScore
  have E : (fun e : a×a=>u e.1*u e.2)=(fun e=> -u e.1 * (-u e.2)) := by
    funext i
    grind
  rw [E]

theorem mass_neg_map {a : Type} (u : a→R) (L : List a) :
    mass (L.map u)= -(mass (L.map (fun i=> -u i))) := by
  induction L with
  | nil => simp [mass] <;> grind
  | cons i L ih =>
    simp only [mass,List.map_cons,List.foldr_cons] at *
    grind

theorem kept_with_maxima_score {a : Type} (u : a→R) (p q : a) (P Q : List a)
    (hp : ∀ i∈P,0≤u i ∧ u i≤u p) (hq : ∀ j∈Q,0≤ -u j ∧ -u j≤ -u q) :
    0≤pairScore u (keptWithMaxima p q P Q) := by
  unfold keptWithMaxima
  rw [pairScore_append,pairScore_append,within_pair_score,pairScore_neg u (withinList (q::Q)),
    within_pair_score,pairScore_list_cart,mass_neg_map u Q]
  have hP : ∀ a∈P.map u,0≤a ∧ a≤u p := by
    intro a ha
    obtain ⟨i,hi,E⟩ := List.mem_map.mp ha
    rw [←E]
    exact hp i hi
  have hQ : ∀ a∈Q.map (fun i=> -u i),0≤a ∧ a≤ -u q := by
    intro a ha
    obtain ⟨i,hi,E⟩ := List.mem_map.mp ha
    rw [←E]
    exact hq i hi
  have H := real_kept_mass (P.map u) (Q.map (fun i=> -u i)) (u p) (-u q) hP hQ
  simp only [List.map_cons]
  grind

theorem signed_nonempty_groups_selection {a : Type} (u : a→R) (L : List a)
    (hp : ∃ i∈L,0≤u i) (hq : ∃ j∈L,u j<0) :
    ∃ p q P Q, L.Perm ((p::P)++(q::Q)) ∧
      (∀ i∈p::P,0≤u i) ∧ (∀ j∈q::Q,u j<0) ∧
      (∀ i∈P,u i≤u p) ∧ (∀ j∈Q, -u j≤ -u q) ∧
      2*(keptWithMaxima p q P Q).length+(L.length-1)=
        (L.length-1)*(L.length-1) ∧ 0≤pairScore u (keptWithMaxima p q P Q) := by
  classical
  let f : a→Bool := fun i=>decide (0≤u i)
  let A := L.filter f
  let B := L.filter (fun i=> !(f i))
  obtain ⟨i,hi,hI⟩ := hp
  obtain ⟨j,hj,hJ⟩ := hq
  have iA : i∈A := by simp [A,f,hi,hI]
  have jB : j∈B := by
    have H : ¬0≤u j := by grind
    simp [B,f,hj,H]
  have hAn : A≠[] := fun H=>by rw [H] at iA; exact List.not_mem_nil iA
  have hBn : B≠[] := fun H=>by rw [H] at jB; exact List.not_mem_nil jB
  obtain ⟨p,P,hP,pMax⟩ := choose_one_maximum u A hAn
  obtain ⟨q,Q,hQ,qMax⟩ := choose_one_maximum (fun i=> -u i) B hBn
  have perm := (partition_by_bool_perm f L).trans (hP.append hQ)
  have pp : ∀ i∈p::P,0≤u i := by
    intro i hi
    have H := hP.symm.subset hi
    simpa [A,f,List.mem_filter] using (List.mem_filter.mp H).2
  have qq : ∀ i∈q::Q,u i<0 := by
    intro i hi
    have H := hQ.symm.subset hi
    have NN : ¬0≤u i := by simpa [B,f,List.mem_filter] using (List.mem_filter.mp H).2
    grind
  have C := perm.length_eq
  simp only [List.length_append,List.length_cons] at C
  have C' : L.length-1=P.length+Q.length+1 := by omega
  refine ⟨p,q,P,Q,perm,pp,qq,pMax,qMax,?_,?_⟩
  · rw [C']
    exact kept_with_maxima_count p q P Q
  · apply kept_with_maxima_score
    · exact fun a ha=>⟨pp a (List.mem_cons_of_mem _ ha),pMax a ha⟩
    · intro a ha
      have H := qq a (List.mem_cons_of_mem _ ha)
      exact ⟨by grind,qMax a ha⟩

theorem within_pair_mem {a : Type} (L : List a) (e : a×a) (h : e∈withinList L) :
    e.1∈L ∧ e.2∈L ∧ (L.Nodup→e.1≠e.2) := by
  induction L with
  | nil => simp [withinList] at h
  | cons i L ih =>
    rcases List.mem_append.mp h with H|H
    · obtain ⟨j,hj,E⟩ := List.mem_map.mp H
      rw [←E]
      refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ hj,fun hn eq=>?_⟩
      exact (List.nodup_cons.mp hn).1 (by change i=j at eq; simpa only [eq] using hj)
    · obtain ⟨h1,h2,h3⟩ := ih H
      exact ⟨List.mem_cons_of_mem _ h1,List.mem_cons_of_mem _ h2,
        fun hn=>h3 (List.nodup_cons.mp hn).2⟩

theorem cart_pair_mem {a : Type} (P Q : List a) (e : a×a) (h : e∈listCart P Q) :
    e.1∈P ∧ e.2∈Q := by
  obtain ⟨i,hi,HH⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,E⟩ := List.mem_map.mp HH
  rw [←E]
  exact ⟨hi,hj⟩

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
