import AWGNZeroMergedFamiliesTargetFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem two_heterogeneous_zero_merges_target_edges {m n d a b f : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R)
    (sp : ∀ t,0<s t)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (a0 : ∀ t i,0≤α t i) (b0 : ∀ t i,0≤β t i)
    (a1 : ∀ t,finSum (α t)=1) (b1 : ∀ t,finSum (β t)=1)
    (P : ZeroMergedBlockCrossPacket W Z o good s K S A α)
    (Q : ZeroMergedBlockCrossPacket W Z o good s K S B β)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0) :
    HasTargetDotEdges (2+f) (fun t=>Fin.addCases (m:=2)
      (Fin.cases (coordinates (fun i=>Z t (A i)) (α t))
        (fun _ : Fin 1=>coordinates (fun i=>Z t (B i)) (β t))) (fun i=>Z t (F i))) := by
  let sz : Fin 2→Nat := Fin.cases a (fun _=>b)
  let src : (i : Fin 2)→Fin (sz i)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (sz i)→CentroidBlock m) A (fun _=>B)
  let w : Nat→(i : Fin 2)→Fin (sz i)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (sz i)→R) (α t) (fun _=>β t)
  have g i : ∀ j,good (src i j) := Fin.cases (motive:=fun i=>∀ j,good (src i j)) ag (fun _=>bg) i
  have dis i j : i≠j→∀ x y,src i x≠src j y := by
    refine Fin.cases (motive:=fun i=>i≠j→∀ x y,src i x≠src j y) ?_ ?_ i
    · refine Fin.cases (motive:=fun j=>(0:Fin 2)≠j→∀ x y,src 0 x≠src j y)
        (fun h=>False.elim (h rfl)) (fun _ _ x y=>Ne.symm (ba y x)) j
    · intro l
      refine Fin.cases (motive:=fun j=>l.succ≠j→∀ x y,src l.succ x≠src j y) (fun _=>ba) ?_ j
      intro j h
      exact False.elim (h (congrArg Fin.succ (Subsingleton.elim l j)))
  have fdis i j : ∀ k,F i≠src j k :=
    Fin.cases (motive:=fun j=>∀ k,F i≠src j k) (fa i) (fun _=>fb i) j
  have w0 t i : ∀ j,0≤w t i j := Fin.cases (motive:=fun i=>∀ j,0≤w t i j) (a0 t) (fun _=>b0 t) i
  have w1 t i : finSum (w t i)=1 := Fin.cases (motive:=fun i=>finSum (w t i)=1) (a1 t) (fun _=>b1 t) i
  let pack : ∀ i,ZeroMergedBlockCrossPacket W Z o good s K S (src i) (fun t=>w t i) :=
    Fin.cases (motive:=fun i=>ZeroMergedBlockCrossPacket W Z o good s K S (src i) (fun t=>w t i)) P (fun _=>Q)
  have H := zero_merged_block_family_scores W Z o good s K S sp sz src F g fg dis fdis F0 w w0 w1 pack
  have eq t i : coordinates (fun j=>Z t (src i j)) (w t i)=
      Fin.cases (coordinates (fun i=>Z t (A i)) (α t)) (fun _ : Fin 1=>coordinates (fun i=>Z t (B i)) (β t)) i :=
    Fin.cases (motive:=fun i=>coordinates (fun j=>Z t (src i j)) (w t i)=
      Fin.cases (coordinates (fun i=>Z t (A i)) (α t)) (fun _ : Fin 1=>coordinates (fun i=>Z t (B i)) (β t)) i) rfl (fun _=>rfl) i
  simpa only [eq] using H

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
