import AWGNRankOneRelativeError
import AWGNOrientedPairUniqueness

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem fold_pair_score_scale {a : Type} (L : List (a×a)) (u : a→R) (s : R) :
    (L.map (fun e=>s*u e.1*u e.2)).foldr (·+·) 0=s*pairScore u L := by
  induction L with
  | nil => simp [pairScore,AwgnFieldToolkit.mul_zero]
  | cons i L ih =>
    unfold pairScore at ih ⊢
    simp only [List.map_cons,List.foldr_cons,ih]
    grind

theorem le_fold_scores_by_terms {a : Type} (L : List a) (f g : a→R) (D : R)
    (h : ∀ i∈L,f i-D≤g i) :
    (L.map f).foldr (·+·) 0-(L.length:R)*D≤(L.map g).foldr (·+·) 0 := by
  induction L with
  | nil =>
    change (0:R)-(0:R)*D≤0
    grind
  | cons i L ih =>
    have hi := h i (by simp)
    have H := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.foldr_cons,List.length_cons]
    have E : ((L.length+1:Nat):R)=(L.length:R)+1 := by
      change ofRat ((L.length+1:Nat):Rat)=ofRat (L.length:Rat)+ofRat 1
      rw [←ofRat_add]
      congr 1
      push_cast
      rfl
    rw [E]
    grind

theorem pairs_rank_one_scores {a : Type} (u : a→R) (S : a→a→R)
    (L : List a) (hn : L.Nodup) (hL : 2≤L.length)
    (s C η ζ : R) (hs : 0≤s) (hη0 : 0≤η) (hη : η≤1/2)
    (hlo : ∀ i∈L,∀ j∈L,i≠j→s*u i*u j-η*(s*realAbs (u i)*realAbs (u j))-ζ≤S i j)
    (hhi : ∀ i∈L,∀ j∈L,i≠j→S i j≤C) :
    ∃ kept : List (a×a),
      2*kept.length+(L.length-1)=(L.length-1)*(L.length-1) ∧
      (∀ e∈kept,e.1∈L ∧ e.2∈L ∧ e.1≠e.2) ∧ NoMixedOrientation kept ∧
      -((kept.length:R)*(η*(2*(C+ζ))+ζ))≤(kept.map (fun e=>S e.1 e.2)).foldr (·+·) 0 := by
  classical
  have BP i (hi : i∈L) j (hj : j∈L) (hij : i≠j)
      (sg : (0≤u i ∧ 0≤u j)∨(u i≤0 ∧ u j≤0)) :
      s*realAbs (u i)*realAbs (u j)≤2*(C+ζ) :=
    same_sign_relative_score_caps s (u i) (u j) η ζ C (S i j) hs hη sg
      (hlo i hi j hj hij) (hhi i hi j hj hij)
  have final (K : List (a×a)) (hS : 0≤pairScore u K)
      (hMem : ∀ e∈K,e.1∈L ∧ e.2∈L ∧ e.1≠e.2)
      (hB : ∀ e∈K,s*realAbs (u e.1)*realAbs (u e.2)≤2*(C+ζ)) :
        -((K.length:R)*(η*(2*(C+ζ))+ζ))≤(K.map (fun e=>S e.1 e.2)).foldr (·+·) 0 := by
    have H := le_fold_scores_by_terms K (fun e=>s*u e.1*u e.2) (fun e=>S e.1 e.2)
      (η*(2*(C+ζ))+ζ) (fun e he=>by
        obtain ⟨hi,hj,H⟩ := hMem e he
        have J := hlo e.1 hi e.2 hj H
        have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hB e he) hη0
        grind)
    rw [fold_pair_score_scale] at H
    have S0 := AwgnFieldToolkit.mul_nonneg hs hS
    grind
  by_cases hp : ∃ i∈L,0≤u i
  · by_cases hq : ∃ j∈L,u j<0
    · obtain ⟨p,q,P,Q,e,PP,QQ,pMax,qMax,hcount,hscore⟩ :=
        signed_nonempty_groups_selection u L hp hq
      let K := keptWithMaxima p q P Q
      have eN := e.nodup hn
      obtain ⟨nP,nQ,Dis⟩ := List.nodup_append.mp eN
      have Lp i (hi : i∈p::P) : i∈L := e.symm.subset (List.mem_append.mpr (Or.inl hi))
      have Lq i (hi : i∈q::Q) : i∈L := e.symm.subset (List.mem_append.mpr (Or.inr hi))
      have casesK e' (he : e'∈K) :
          e'∈withinList (p::P) ∨ e'∈withinList (q::Q) ∨ e'.1∈P ∧ e'.2∈Q := by
        rcases List.mem_append.mp he with he|he
        · exact (List.mem_append.mp he).elim Or.inl (fun h=>Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (cart_pair_mem P Q e' he))
      have hMem e' (he : e'∈K) : e'.1∈L ∧ e'.2∈L ∧ e'.1≠e'.2 := by
        rcases casesK e' he with h|h|h
        · obtain ⟨a,b,c⟩ := within_pair_mem _ _ h
          exact ⟨Lp _ a,Lp _ b,c nP⟩
        · obtain ⟨a,b,c⟩ := within_pair_mem _ _ h
          exact ⟨Lq _ a,Lq _ b,c nQ⟩
        · have a := List.mem_cons_of_mem p h.1
          have b := List.mem_cons_of_mem q h.2
          exact ⟨Lp _ a,Lq _ b,Dis _ a _ b⟩
      refine ⟨K,hcount,hMem,kept_oriented_unique p q P Q eN,final K hscore hMem (fun e' he=>?_)⟩
      obtain ⟨h1,h2,h12⟩ := hMem e' he
      rcases casesK e' he with h|h|h
      · obtain ⟨a,b,_⟩ := within_pair_mem _ _ h
        exact BP _ h1 _ h2 h12 (Or.inl ⟨PP _ a,PP _ b⟩)
      · obtain ⟨a,b,_⟩ := within_pair_mem _ _ h
        exact BP _ h1 _ h2 h12 (Or.inr ⟨by have H:=QQ _ a;grind,by have H:=QQ _ b;grind⟩)
      · have a := List.mem_cons_of_mem p h.1
        have b := List.mem_cons_of_mem q h.2
        have P0 := PP _ a
        have Q0 := QQ _ b
        have p0 := PP p List.mem_cons_self
        have q0 := QQ q List.mem_cons_self
        have hP : e'.1≠p := fun e=>(List.nodup_cons.mp nP).1 (e ▸ h.1)
        have hQ : e'.2≠q := fun e=>(List.nodup_cons.mp nQ).1 (e ▸ h.2)
        have A := BP _ h1 p (Lp _ (by simp)) hP (Or.inl ⟨P0,p0⟩)
        have B := BP _ h2 q (Lq _ (by simp)) hQ (Or.inr ⟨by grind,by grind⟩)
        have Ew1 i (hi : 0≤u i) : realAbs (u i)=u i := by simp [realAbs,hi]
        have Ew2 i (hi : u i<0) : realAbs (u i)= -u i := by
          have H : ¬0≤u i := by grind
          simp [realAbs,H]
        rw [Ew1 _ P0,Ew1 _ p0] at A
        rw [Ew2 _ Q0,Ew2 _ q0] at B
        rw [Ew1 _ P0,Ew2 _ Q0]
        exact (kept_cross_scaled_bound s (u e'.1) (-u e'.2) (u p) (-u q)
          (2*(C+ζ)) hs P0 (by grind) (pMax _ h.1) (qMax _ h.2) A B).2
    · have H : ∀ i∈L,0≤u i := fun i hi=>by
        by_cases h : 0≤u i
        · exact h
        · exact False.elim (hq ⟨i,hi,by grind⟩)
      cases L with
      | nil => simp at hL
      | cons i L =>
        let K := withinList L
        have hc : 2*K.length+((i::L).length-1)=((i::L).length-1)*((i::L).length-1) :=
          within_list_count L
        have hMem e (he : e∈K) : e.1∈i::L ∧ e.2∈i::L ∧ e.1≠e.2 := by
          obtain ⟨a,b,c⟩ := within_pair_mem L e he
          exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c (List.nodup_cons.mp hn).2⟩
        have nonnegL : ∀ xs : List a,(∀ j∈xs,0≤u j)→0≤pairs (xs.map u) := by
          intro xs h
          induction xs with
          | nil => simp [pairs] <;> grind
          | cons x xs ih =>
            have J y (hy : y∈xs) := h y (List.mem_cons_of_mem _ hy)
            have P := sum_over_list_nonnegative u xs J
            have A := AwgnFieldToolkit.mul_nonneg (h x (by simp)) P
            have B := ih J
            simp only [List.map_cons,pairs,mass]
            grind
        have hS : 0≤pairScore u K := by
          rw [within_pair_score]
          exact nonnegL L (fun j hj=>H j (List.mem_cons_of_mem _ hj))
        exact ⟨K,hc,hMem,within_oriented_unique L (List.nodup_cons.mp hn).2,final K hS hMem (fun e he=>by
          obtain ⟨a,b,c⟩ := hMem e he
          exact BP _ a _ b c (Or.inl ⟨H _ a,H _ b⟩))⟩
  · have H : ∀ i∈L,u i≤0 := fun i hi=>by
      have T : ¬0≤u i := fun h=>hp ⟨i,hi,h⟩
      grind
    cases L with
    | nil => simp at hL
    | cons i L =>
      let K := withinList L
      have hc : 2*K.length+((i::L).length-1)=((i::L).length-1)*((i::L).length-1) :=
        within_list_count L
      have hMem e (he : e∈K) : e.1∈i::L ∧ e.2∈i::L ∧ e.1≠e.2 := by
        obtain ⟨a,b,c⟩ := within_pair_mem L e he
        exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c (List.nodup_cons.mp hn).2⟩
      have nonnegL : ∀ xs : List a,(∀ j∈xs,u j≤0)→0≤pairs (xs.map (fun j=> -u j)) := by
        intro xs h
        induction xs with
        | nil => simp [pairs] <;> grind
        | cons x xs ih =>
          have J y (hy : y∈xs) := h y (List.mem_cons_of_mem _ hy)
          have P := sum_over_list_nonnegative (fun y=> -u y) xs (fun y hy=>by have T:=J y hy;grind)
          have A := AwgnFieldToolkit.mul_nonneg (show 0≤ -u x by have T:=h x (by simp);grind) P
          have B := ih J
          simp only [List.map_cons,pairs,mass]
          grind
      have hS : 0≤pairScore u K := by
        rw [pairScore_neg,within_pair_score]
        exact nonnegL L (fun j hj=>H j (List.mem_cons_of_mem _ hj))
      exact ⟨K,hc,hMem,within_oriented_unique L (List.nodup_cons.mp hn).2,final K hS hMem (fun e he=>by
        obtain ⟨a,b,c⟩ := hMem e he
        exact BP _ a _ b c (Or.inr ⟨H _ a,H _ b⟩))⟩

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
