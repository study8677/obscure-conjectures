import AWGNThreeBlockRelativeRatioLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

set_option maxHeartbeats 5000000 in
theorem guard_family_entry_rates_from_singletons {a g d : Nat}
    (s : Nat→R) (K : R)
    (A : Nat→Fin a→Fin d→R) (D : Nat→Fin g→Fin d→R)
    (u : Nat→Fin a→R) (v : Nat→Fin g→R)
    (AA : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*u t j/u t i) 0)
    (AD : ∀ k (i j : Fin (a+1)),RealConverges (fun t=>s t*s t*
      zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (A t) (fun _ : Fin 1=>D t k)) K i j*
      (Fin.addCases (motive:=fun _=>R) (u t) (fun _ : Fin 1=>v t k)) j/
      (Fin.addCases (motive:=fun _=>R) (u t) (fun _ : Fin 1=>v t k)) i) 0)
    (DD : ∀ (k l : Fin g), k≠l→∀ (i j : Fin (1+1)),RealConverges (fun t=>s t*s t*
      zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (fun _ : Fin 1=>D t k) (fun _ : Fin 1=>D t l)) K i j*
      (Fin.addCases (motive:=fun _=>R) (fun _ : Fin 1=>v t k) (fun _ : Fin 1=>v t l)) j/
      (Fin.addCases (motive:=fun _=>R) (fun _ : Fin 1=>v t k) (fun _ : Fin 1=>v t l)) i) 0) :
    ∀ i j,RealConverges (fun t=>s t*s t*
      zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (A t) (D t)) K i j*
      (Fin.addCases (motive:=fun _=>R) (u t) (v t)) j/(Fin.addCases (motive:=fun _=>R) (u t) (v t)) i) 0 := by
  let Y := fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (A t) (D t)
  let V := fun t=>Fin.addCases (motive:=fun _=>R) (u t) (v t)
  let Rate := fun i j=>RealConverges (fun t=>s t*s t*zeroSelfDeficit (Y t) K i j*V t j/V t i) 0
  change ∀ i j,Rate i j
  have aa (i j : Fin a) : Rate (Fin.castAdd g i) (Fin.castAdd g j) :=
    lifted_merge_entry_rate s K A Y u V (Fin.castAdd g)
      (fun _ _ h=>Fin.ext (congrArg (fun x : Fin (a+g)=>x.val) h))
      (fun t i=>by simp only [Y,Fin.addCases_left]) (fun t i=>by simp only [V,Fin.addCases_left]) i j (AA i j)
  let F (k : Fin g) : Fin (a+1)→Fin (a+g) := Fin.addCases (Fin.castAdd g) (fun _ : Fin 1=>Fin.natAdd a k)
  have fl k i : (F k i).val=if i.val<a then i.val else a+k.val := by
    refine Fin.addCases (motive:=fun i=>(F k i).val=if i.val<a then i.val else a+k.val) ?_ ?_ i
    · intro j;simp only [F,Fin.addCases_left,Fin.val_castAdd,j.isLt,ite_true]
    · intro j;simp only [F,Fin.addCases_right,Fin.val_natAdd];rw [ite_eq_right (by omega)]
  have fi k : Function.Injective (F k) := by
    intro i j e
    have h := congrArg (fun x : Fin (a+g)=>x.val) e
    rw [fl,fl] at h
    apply Fin.ext
    have hI := i.isLt
    have hJ := j.isLt
    split at h <;> (split at h <;> omega)
  have ad k i j : Rate (F k i) (F k j) :=
    lifted_merge_entry_rate s K
      (fun t=>Fin.addCases (motive:=fun _=>Fin d→R) (A t) (fun _ : Fin 1=>D t k)) Y
      (fun t=>Fin.addCases (motive:=fun _=>R) (u t) (fun _ : Fin 1=>v t k)) V (F k) (fi k)
      (fun t i=>Fin.addCases (motive:=fun i=>Y t (F k i)=Fin.addCases (motive:=fun _=>Fin d→R) (A t) (fun _ : Fin 1=>D t k) i)
        (fun j=>by simp only [Y,F,Fin.addCases_left]) (fun j=>by simp only [Y,F,Fin.addCases_right]) i)
      (fun t i=>Fin.addCases (motive:=fun i=>V t (F k i)=Fin.addCases (motive:=fun _=>R) (u t) (fun _ : Fin 1=>v t k) i)
        (fun j=>by simp only [V,F,Fin.addCases_left]) (fun j=>by simp only [V,F,Fin.addCases_right]) i) i j (AD k i j)
  have dd (k l : Fin g) : Rate (Fin.natAdd a k) (Fin.natAdd a l) := by
    by_cases e : k=l
    · subst l
      unfold Rate
      have H t : s t*s t*zeroSelfDeficit (Y t) K (Fin.natAdd a k) (Fin.natAdd a k)*V t (Fin.natAdd a k)/V t (Fin.natAdd a k)=0 := by
        rw [show zeroSelfDeficit (Y t) K (Fin.natAdd a k) (Fin.natAdd a k)=0 by simp [zeroSelfDeficit]]
        grind only
      simpa only [H] using limit_const (0:R)
    have ne : Fin.natAdd a k≠Fin.natAdd a l := by
      intro h;apply e;apply Fin.ext
      have q := congrArg (fun x : Fin (a+g)=>x.val) h
      simp only [Fin.val_natAdd] at q
      omega
    have neq : Fin.castAdd 1 (0 : Fin 1)≠Fin.natAdd 1 (0 : Fin 1) := by decide
    simpa only [Rate,Y,V,zeroSelfDeficit,ne,neq,ite_false,Fin.addCases_left,Fin.addCases_right] using
      DD k l e (Fin.castAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1))
  intro i j
  refine Fin.addCases (motive:=fun i=>Rate i j) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun j=>Rate (Fin.castAdd g i) j) (aa i) ?_ j
    intro k
    simpa only [F,Fin.addCases_left,Fin.addCases_right] using ad k (Fin.castAdd 1 i) (Fin.natAdd a (0:Fin 1))
  · intro k
    refine Fin.addCases (motive:=fun j=>Rate (Fin.natAdd a k) j) ?_ (dd k) j
    intro i
    simpa only [F,Fin.addCases_left,Fin.addCases_right] using ad k (Fin.natAdd a (0:Fin 1)) (Fin.castAdd 1 i)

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
