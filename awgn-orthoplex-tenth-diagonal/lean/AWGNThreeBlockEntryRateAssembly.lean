import AWGNThreePairMergeEntryRates
import AWGNCompactMixedScaleProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum coordinates)

def entryJoin3 {a b c : Nat} {X : Type} (A : Fin a→X) (B : Fin b→X) (C : Fin c→X) :
    Fin ((a+b)+c)→X :=
  Fin.addCases (Fin.addCases A B) C

theorem entryJoin3_left {a b c : Nat} {X : Type} (A : Fin a→X) (B : Fin b→X) (C : Fin c→X) (i : Fin a) :
    entryJoin3 A B C (Fin.castAdd c (Fin.castAdd b i))=A i := by
  unfold entryJoin3
  rw [Fin.addCases_left,Fin.addCases_left]

theorem entryJoin3_middle {a b c : Nat} {X : Type} (A : Fin a→X) (B : Fin b→X) (C : Fin c→X) (i : Fin b) :
    entryJoin3 A B C (Fin.castAdd c (Fin.natAdd a i))=B i := by
  unfold entryJoin3
  rw [Fin.addCases_left,Fin.addCases_right]

theorem entryJoin3_right {a b c : Nat} {X : Type} (A : Fin a→X) (B : Fin b→X) (C : Fin c→X) (i : Fin c) :
    entryJoin3 A B C (Fin.natAdd (a+b) i)=C i := by
  unfold entryJoin3
  rw [Fin.addCases_right]

theorem lifted_merge_entry_rate {a b d : Nat} (s : Nat→R) (K : R)
    (X : Nat→Fin a→Fin d→R) (Y : Nat→Fin b→Fin d→R)
    (u : Nat→Fin a→R) (v : Nat→Fin b→R)
    (F : Fin a→Fin b) (fi : Function.Injective F)
    (eX : ∀ t i,Y t (F i)=X t i) (ew : ∀ t i,v t (F i)=u t i)
    (i j : Fin a) (L : RealConverges (fun t=>s t*s t*zeroSelfDeficit (X t) K i j*u t j/u t i) 0) :
    RealConverges (fun t=>s t*s t*zeroSelfDeficit (Y t) K (F i) (F j)*v t (F j)/v t (F i)) 0 := by
  have E t : zeroSelfDeficit (Y t) K (F i) (F j)=zeroSelfDeficit (X t) K i j := by
    by_cases eq : i=j
    · subst j
      simp [zeroSelfDeficit]
    · have ne : F i≠F j := fun h=>eq (fi h)
      simp only [zeroSelfDeficit,ne,eq,ite_false,eX]
  simpa only [E,ew] using L

theorem left_middle_entry_lift_injective {a b c : Nat} :
    Function.Injective (Fin.castAdd c : Fin (a+b)→Fin ((a+b)+c)) :=
  fun _ _ h=>Fin.ext (congrArg (fun u : Fin ((a+b)+c)=>u.val) h)

theorem left_right_entry_lift_injective {a b c : Nat} :
    Function.Injective (Fin.addCases
      (fun i : Fin a=>Fin.castAdd c (Fin.castAdd b i))
      (fun j : Fin c=>Fin.natAdd (a+b) j)) := by
  intro i j
  let F : Fin (a+c)→Fin ((a+b)+c) := Fin.addCases
    (fun i : Fin a=>Fin.castAdd c (Fin.castAdd b i)) (fun j : Fin c=>Fin.natAdd (a+b) j)
  change F i=F j→i=j
  refine Fin.addCases (motive:=fun i=>F i=F j→i=j) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun j=>F (Fin.castAdd c i)=F j→Fin.castAdd c i=j) ?_ ?_ j
    · intro j e
      have eq := congrArg (fun i : Fin ((a+b)+c)=>i.val) e
      simp only [F,Fin.addCases_left,Fin.val_castAdd] at eq
      exact congrArg (Fin.castAdd c) (Fin.ext eq)
    · intro j e
      have eq := congrArg (fun i : Fin ((a+b)+c)=>i.val) e
      simp only [F,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd] at eq
      have _ := i.isLt
      omega
  · intro i
    refine Fin.addCases (motive:=fun j=>F (Fin.natAdd a i)=F j→Fin.natAdd a i=j) ?_ ?_ j
    · intro j e
      have eq := congrArg (fun i : Fin ((a+b)+c)=>i.val) e
      simp only [F,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd] at eq
      have _ := j.isLt
      omega
    · intro j e
      have eq := congrArg (fun i : Fin ((a+b)+c)=>i.val) e
      simp only [F,Fin.addCases_right,Fin.val_natAdd] at eq
      exact congrArg (Fin.natAdd a) (Fin.ext (by omega))

theorem middle_right_entry_lift_injective {a b c : Nat} :
    Function.Injective (Fin.addCases
      (fun i : Fin b=>Fin.castAdd c (Fin.natAdd a i))
      (fun j : Fin c=>Fin.natAdd (a+b) j)) := by
  intro i j
  let F : Fin (b+c)→Fin ((a+b)+c) := Fin.addCases
    (fun i : Fin b=>Fin.castAdd c (Fin.natAdd a i)) (fun j : Fin c=>Fin.natAdd (a+b) j)
  have h i : (F i).val=a+i.val := by
    refine Fin.addCases (motive:=fun i=>(F i).val=a+i.val) ?_ ?_ i
    · intro j;simp only [F,Fin.addCases_left,Fin.val_castAdd,Fin.val_natAdd]
    · intro j;simp only [F,Fin.addCases_right,Fin.val_natAdd];omega
  intro e
  have E := congrArg (fun i : Fin ((a+b)+c)=>i.val) e
  rw [h,h] at E
  exact Fin.ext (by omega)

theorem fin_join3_relation_of_pairwise {a b c : Nat} (Rate : Fin ((a+b)+c)→Fin ((a+b)+c)→Prop)
    (rab : ∀ i j : Fin (a+b),Rate (Fin.castAdd c i) (Fin.castAdd c j))
    (rac : ∀ i j : Fin (a+c),Rate
      (Fin.addCases (fun i : Fin a=>Fin.castAdd c (Fin.castAdd b i)) (Fin.natAdd (a+b)) i)
      (Fin.addCases (fun i : Fin a=>Fin.castAdd c (Fin.castAdd b i)) (Fin.natAdd (a+b)) j))
    (rbc : ∀ i j : Fin (b+c),Rate
      (Fin.addCases (fun i : Fin b=>Fin.castAdd c (Fin.natAdd a i)) (Fin.natAdd (a+b)) i)
      (Fin.addCases (fun i : Fin b=>Fin.castAdd c (Fin.natAdd a i)) (Fin.natAdd (a+b)) j)) :
    ∀ i j,Rate i j := by
  intro i j
  refine Fin.addCases (motive:=fun i=>Rate i j) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun j=>Rate (Fin.castAdd c i) j) (rab i) ?_ j
    intro j
    refine Fin.addCases (motive:=fun i=>Rate (Fin.castAdd c i) (Fin.natAdd (a+b) j)) ?_ ?_ i
    · intro i;simpa only [Fin.addCases_left,Fin.addCases_right] using rac (Fin.castAdd c i) (Fin.natAdd a j)
    · intro i;simpa only [Fin.addCases_left,Fin.addCases_right] using rbc (Fin.castAdd c i) (Fin.natAdd b j)
  · intro i
    refine Fin.addCases (motive:=fun j=>Rate (Fin.natAdd (a+b) i) j) ?_ ?_ j
    · intro j
      refine Fin.addCases (motive:=fun j=>Rate (Fin.natAdd (a+b) i) (Fin.castAdd c j)) ?_ ?_ j
      · intro j;simpa only [Fin.addCases_left,Fin.addCases_right] using rac (Fin.natAdd a i) (Fin.castAdd c j)
      · intro j;simpa only [Fin.addCases_left,Fin.addCases_right] using rbc (Fin.natAdd b i) (Fin.castAdd c j)
    · intro j;simpa only [Fin.addCases_right] using rac (Fin.natAdd a i) (Fin.natAdd a j)


set_option maxHeartbeats 6500000 in
theorem three_block_entry_rates_from_pairwise {a b c d : Nat}
    (s : Nat→R) (K : R)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R) (C : Nat→Fin c→Fin d→R)
    (u : Nat→Fin a→R) (v : Nat→Fin b→R) (w : Nat→Fin c→R)
    (AB : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (A t) (B t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (u t) (v t)) j/(Fin.addCases (motive:=fun _=>R) (u t) (v t)) i) 0)
    (AC : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (A t) (C t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (u t) (w t)) j/(Fin.addCases (motive:=fun _=>R) (u t) (w t)) i) 0)
    (BC : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (B t) (C t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (v t) (w t)) j/(Fin.addCases (motive:=fun _=>R) (v t) (w t)) i) 0) :
    let Y := fun t=>entryJoin3 (A t) (B t) (C t)
    let z := fun t=>entryJoin3 (u t) (v t) (w t)
    ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Y t) K i j*z t j/z t i) 0 := by
  intro Y z
  let Rate := fun (i j : Fin ((a+b)+c))=>RealConverges (fun t=>s t*s t*zeroSelfDeficit (Y t) K i j*z t j/z t i) 0
  let F : Fin (a+c)→Fin ((a+b)+c) :=
    Fin.addCases (fun i : Fin a=>Fin.castAdd c (Fin.castAdd b i)) (Fin.natAdd (a+b))
  let G : Fin (b+c)→Fin ((a+b)+c) :=
    Fin.addCases (fun i : Fin b=>Fin.castAdd c (Fin.natAdd a i)) (Fin.natAdd (a+b))
  have rab (i j : Fin (a+b)) : Rate (Fin.castAdd c i) (Fin.castAdd c j) :=
    lifted_merge_entry_rate s K (fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (A t) (B t)) Y
      (fun t=>Fin.addCases (motive:=fun _=>R) (u t) (v t)) z (Fin.castAdd c) left_middle_entry_lift_injective
      (fun t i=>by simp only [Y,entryJoin3,Fin.addCases_left])
      (fun t i=>by simp only [z,entryJoin3,Fin.addCases_left]) i j (AB i j)
  have rac (i j : Fin (a+c)) : Rate (F i) (F j) :=
    lifted_merge_entry_rate s K (fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (A t) (C t)) Y
      (fun t=>Fin.addCases (motive:=fun _=>R) (u t) (w t)) z F left_right_entry_lift_injective
      (fun t i=>Fin.addCases (motive:=fun i=>Y t (F i)=Fin.addCases (motive:=fun _=>Fin d→R) (A t) (C t) i)
        (fun j=>by simp only [Y,F,Fin.addCases_left,entryJoin3_left])
        (fun j=>by simp only [Y,F,Fin.addCases_right,entryJoin3_right]) i)
      (fun t i=>Fin.addCases (motive:=fun i=>z t (F i)=Fin.addCases (motive:=fun _=>R) (u t) (w t) i)
        (fun j=>by simp only [z,F,Fin.addCases_left,entryJoin3_left])
        (fun j=>by simp only [z,F,Fin.addCases_right,entryJoin3_right]) i) i j (AC i j)
  have rbc (i j : Fin (b+c)) : Rate (G i) (G j) :=
    lifted_merge_entry_rate s K (fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (B t) (C t)) Y
      (fun t=>Fin.addCases (motive:=fun _=>R) (v t) (w t)) z G middle_right_entry_lift_injective
      (fun t i=>Fin.addCases (motive:=fun i=>Y t (G i)=Fin.addCases (motive:=fun _=>Fin d→R) (B t) (C t) i)
        (fun j=>by simp only [Y,G,Fin.addCases_left,entryJoin3_middle])
        (fun j=>by simp only [Y,G,Fin.addCases_right,entryJoin3_right]) i)
      (fun t i=>Fin.addCases (motive:=fun i=>z t (G i)=Fin.addCases (motive:=fun _=>R) (v t) (w t) i)
        (fun j=>by simp only [z,G,Fin.addCases_left,entryJoin3_middle])
        (fun j=>by simp only [z,G,Fin.addCases_right,entryJoin3_right]) i) i j (BC i j)
  exact fin_join3_relation_of_pairwise Rate rab rac rbc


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
