import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNThreeBlockEntryRateAssembly
namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 14000000 in
theorem four_block_entry_rates_from_pairwise {a b c e d : Nat}
    (s : Nat→R) (K : R)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R) (C : Nat→Fin c→Fin d→R) (D : Nat→Fin e→Fin d→R)
    (u : Nat→Fin a→R) (v : Nat→Fin b→R) (w : Nat→Fin c→R) (x : Nat→Fin e→R)
    (AB : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (A t) (B t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (u t) (v t)) j/(Fin.addCases (motive:=fun _=>R) (u t) (v t)) i) 0)
    (AC : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (A t) (C t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (u t) (w t)) j/(Fin.addCases (motive:=fun _=>R) (u t) (w t)) i) 0)
    (BC : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (B t) (C t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (v t) (w t)) j/(Fin.addCases (motive:=fun _=>R) (v t) (w t)) i) 0)
    (AD : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (A t) (D t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (u t) (x t)) j/(Fin.addCases (motive:=fun _=>R) (u t) (x t)) i) 0)
    (BD : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (B t) (D t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (v t) (x t)) j/(Fin.addCases (motive:=fun _=>R) (v t) (x t)) i) 0)
    (CD : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (C t) (D t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (w t) (x t)) j/(Fin.addCases (motive:=fun _=>R) (w t) (x t)) i) 0) :
    let Y := fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (entryJoin3 (A t) (B t) (C t)) (D t)
    let z := fun t=>Fin.addCases (motive:=fun _=>R) (entryJoin3 (u t) (v t) (w t)) (x t)
    ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (Y t) K i j*z t j/z t i) 0 := by
  intro Y z
  let Rate := fun (i j : Fin (((a+b)+c)+e))=>RealConverges (fun t=>s t*s t*zeroSelfDeficit (Y t) K i j*z t j/z t i) 0
  let M := ((a+b)+c)
  have mid := three_block_entry_rates_from_pairwise s K A B C u v w AB AC BC
  have rr (i j : Fin M) : Rate (Fin.castAdd e i) (Fin.castAdd e j) :=
    lifted_merge_entry_rate s K (fun t=>entryJoin3 (A t) (B t) (C t)) Y
      (fun t=>entryJoin3 (u t) (v t) (w t)) z (Fin.castAdd e)
      (fun _ _ h=>Fin.ext (congrArg (fun i : Fin (M+e)=>i.val) h))
      (fun t i=>by simp only [Y,Fin.addCases_left]) (fun t i=>by simp only [z,Fin.addCases_left]) i j (mid i j)
  let PA : Fin (a+e)→Fin (M+e) := Fin.addCases (motive:=fun _=>Fin (M+e))
    (fun i : Fin a=>Fin.castAdd e (Fin.castAdd c (Fin.castAdd b i))) (Fin.natAdd M)
  have pA : Function.Injective PA := by
    apply fin_join_injective_disjoint
    · intro i j eq
      apply Fin.ext
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      change i.val=j.val at hv
      exact hv
    · intro i j eq
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      change M+i.val=M+j.val at hv
      exact Fin.ext (by omega)
    · intro i j eq
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      have hi : (Fin.castAdd c (Fin.castAdd b i)).val<M := (Fin.castAdd c (Fin.castAdd b i)).isLt
      change (Fin.castAdd c (Fin.castAdd b i)).val=M+j.val at hv
      omega
  have rA (i j : Fin (a+e)) : Rate (PA i) (PA j) :=
    lifted_merge_entry_rate s K (fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (A t) (D t)) Y
      (fun t=>Fin.addCases (motive:=fun _=>R) (u t) (x t)) z PA pA
      (fun t i=>Fin.addCases (motive:=fun i=>Y t (PA i)=Fin.addCases (motive:=fun _=>Fin d→R) (A t) (D t) i)
        (fun j=>by simp only [Y,PA,Fin.addCases_left,entryJoin3_left]) (fun j=>by simp only [Y,PA,M,Fin.addCases_right]) i)
      (fun t i=>Fin.addCases (motive:=fun i=>z t (PA i)=Fin.addCases (motive:=fun _=>R) (u t) (x t) i)
        (fun j=>by simp only [z,PA,Fin.addCases_left,entryJoin3_left]) (fun j=>by simp only [z,PA,M,Fin.addCases_right]) i) i j (AD i j)
  let PB : Fin (b+e)→Fin (M+e) := Fin.addCases (motive:=fun _=>Fin (M+e))
    (fun i : Fin b=>Fin.castAdd e (Fin.castAdd c (Fin.natAdd a i))) (Fin.natAdd M)
  have pB : Function.Injective PB := by
    apply fin_join_injective_disjoint
    · intro i j eq
      apply Fin.ext
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      change a+i.val=a+j.val at hv
      omega
    · intro i j eq
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      change M+i.val=M+j.val at hv
      exact Fin.ext (by omega)
    · intro i j eq
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      have hi : (Fin.castAdd c (Fin.natAdd a i)).val<M := (Fin.castAdd c (Fin.natAdd a i)).isLt
      change (Fin.castAdd c (Fin.natAdd a i)).val=M+j.val at hv
      omega
  have rB (i j : Fin (b+e)) : Rate (PB i) (PB j) :=
    lifted_merge_entry_rate s K (fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (B t) (D t)) Y
      (fun t=>Fin.addCases (motive:=fun _=>R) (v t) (x t)) z PB pB
      (fun t i=>Fin.addCases (motive:=fun i=>Y t (PB i)=Fin.addCases (motive:=fun _=>Fin d→R) (B t) (D t) i)
        (fun j=>by simp only [Y,PB,Fin.addCases_left,entryJoin3_middle]) (fun j=>by simp only [Y,PB,M,Fin.addCases_right]) i)
      (fun t i=>Fin.addCases (motive:=fun i=>z t (PB i)=Fin.addCases (motive:=fun _=>R) (v t) (x t) i)
        (fun j=>by simp only [z,PB,Fin.addCases_left,entryJoin3_middle]) (fun j=>by simp only [z,PB,M,Fin.addCases_right]) i) i j (BD i j)
  let PC : Fin (c+e)→Fin (M+e) := Fin.addCases (motive:=fun _=>Fin (M+e))
    (fun i : Fin c=>Fin.castAdd e (Fin.natAdd (a+b) i)) (Fin.natAdd M)
  have pC : Function.Injective PC := by
    apply fin_join_injective_disjoint
    · intro i j eq
      apply Fin.ext
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      change a+b+i.val=a+b+j.val at hv
      omega
    · intro i j eq
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      change M+i.val=M+j.val at hv
      exact Fin.ext (by omega)
    · intro i j eq
      have hv := congrArg (fun i : Fin (M+e)=>i.val) eq
      have hi : (Fin.natAdd (a+b) i).val<M := (Fin.natAdd (a+b) i).isLt
      change (Fin.natAdd (a+b) i).val=M+j.val at hv
      omega
  have rC (i j : Fin (c+e)) : Rate (PC i) (PC j) :=
    lifted_merge_entry_rate s K (fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (C t) (D t)) Y
      (fun t=>Fin.addCases (motive:=fun _=>R) (w t) (x t)) z PC pC
      (fun t i=>Fin.addCases (motive:=fun i=>Y t (PC i)=Fin.addCases (motive:=fun _=>Fin d→R) (C t) (D t) i)
        (fun j=>by simp only [Y,PC,Fin.addCases_left,entryJoin3_right]) (fun j=>by simp only [Y,PC,M,Fin.addCases_right]) i)
      (fun t i=>Fin.addCases (motive:=fun i=>z t (PC i)=Fin.addCases (motive:=fun _=>R) (w t) (x t) i)
        (fun j=>by simp only [z,PC,Fin.addCases_left,entryJoin3_right]) (fun j=>by simp only [z,PC,M,Fin.addCases_right]) i) i j (CD i j)
  have cross (i : Fin M) (j : Fin e) : Rate (Fin.castAdd e i) (Fin.natAdd M j) ∧
      Rate (Fin.natAdd M j) (Fin.castAdd e i) := by
    refine Fin.addCases (motive:=fun i=>Rate (Fin.castAdd e i) (Fin.natAdd M j) ∧ Rate (Fin.natAdd M j) (Fin.castAdd e i)) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun i=>Rate (Fin.castAdd e (Fin.castAdd c i)) (Fin.natAdd M j) ∧
        Rate (Fin.natAdd M j) (Fin.castAdd e (Fin.castAdd c i))) ?_ ?_ i
      · intro i
        exact ⟨by simpa only [PA,Fin.addCases_left,Fin.addCases_right] using rA (Fin.castAdd e i) (Fin.natAdd a j),
          by simpa only [PA,Fin.addCases_left,Fin.addCases_right] using rA (Fin.natAdd a j) (Fin.castAdd e i)⟩
      · intro i
        exact ⟨by simpa only [PB,Fin.addCases_left,Fin.addCases_right] using rB (Fin.castAdd e i) (Fin.natAdd b j),
          by simpa only [PB,Fin.addCases_left,Fin.addCases_right] using rB (Fin.natAdd b j) (Fin.castAdd e i)⟩
    · intro i
      exact ⟨by simpa only [PC,Fin.addCases_left,Fin.addCases_right] using rC (Fin.castAdd e i) (Fin.natAdd c j),
        by simpa only [PC,Fin.addCases_left,Fin.addCases_right] using rC (Fin.natAdd c j) (Fin.castAdd e i)⟩
  intro i j
  exact Fin.addCases (motive:=fun i=>Rate i j)
    (fun i=>Fin.addCases (motive:=fun j=>Rate (Fin.castAdd e i) j) (rr i) (fun j=>(cross i j).1) j)
    (fun i=>Fin.addCases (motive:=fun j=>Rate (Fin.natAdd M i) j) (fun j=>(cross j i).2)
      (fun j=>by simpa only [PA,Fin.addCases_right] using rA (Fin.natAdd a i) (Fin.natAdd a j)) j) i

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
