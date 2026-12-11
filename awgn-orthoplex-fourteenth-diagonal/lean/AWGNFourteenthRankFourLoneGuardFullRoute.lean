import AWGNFourteenthRankFourLoneGuardFourCircuitTerminal
import AWGNFourteenthHeightEightFourCircuitCompactPrefix
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_full_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=1) (hh : h=8)
    (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 4→Fin (B.q+(B.b+f))) (c : Fin 4→R),
    Function.Injective I → (∀ i,g (I i)=0) → (∀ i,0<c i) →
    coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V g I c Ii Iz cp cz bas
  have hs : B.q+B.b=4 := by omega
  have le : 4≤B.q+(B.b+f) := by omega
  obtain ⟨zz,_,u,up,bal,bi⟩ := B.height_eight_four_circuit_compact_prefix hs P y I c Ii Iz cp cz bas
  let N (i : Fin 3) : Fin B.q := Fin.cast hq.symm i
  let d : Fin B.b := Fin.cast hb.symm (0:Fin 1)
  have inj : Function.Injective N := fun _ _ e=>Fin.ext (congrArg (fun a : Fin B.q=>a.val) e)
  have idxC (i : Fin 3) : Fin.castLE le (Fin.castAdd 1 i)=Fin.castAdd (B.b+f) (N i) := Fin.ext rfl
  have idxD : Fin.castLE le (3:Fin 4)=Fin.natAdd B.q (Fin.castAdd f d) := Fin.ext (by change 3=B.q;exact hq.symm)
  have wz i : (P.cov (N i)).pk.weight=0 := by
    have h := zz (Fin.castAdd 1 i)
    change g (Fin.castLE le (Fin.castAdd 1 i))=0 at h
    rw [idxC] at h
    simpa only [g,Fin.addCases_left] using h
  let C : Fin 4→Fin (n+7)→R := Fin.cases (P.cov (N 0)).pk.val
    (Fin.cases (P.cov (N 1)).pk.val (Fin.cases (P.cov (N 2)).pk.val (fun _ : Fin 1=>v (B.D d))))
  have rows i : V (Fin.castLE le i)=C i := by
    refine Fin.addCases (m:=3) (n:=1) (motive:=fun i=>V (Fin.castLE le i)=C i) ?_ ?_ i
    · intro i
      rw [idxC]
      simp only [V,Fin.addCases_left]
      rcases (by decide : ∀ j : Fin 3,j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl <;> rfl
    · intro i
      have h : Fin.natAdd 3 i=(3:Fin 4) := Fin.ext (by have h:=i.isLt;change 3+i.val=3;omega)
      rw [h,idxD]
      simp only [V,Fin.addCases_right,Fin.addCases_left]
      rfl
  have t : coordinates C u=(fun _=>0) := (funext rows) ▸ bal
  have i3 : CoordinateIndependent (fun i : Fin 3=>C i.succ) := (funext (fun i : Fin 3=>rows i.succ)) ▸ bi
  have rt := B.three_tail_rank_exact count hq (N 0) (N 1) (N 2)
    (fun e=>(by decide : (0:Fin 3)≠1) (inj e))
    (fun e=>(by decide : (0:Fin 3)≠2) (inj e)) (fun e=>(by decide : (1:Fin 3)≠2) (inj e))
  have hc := B.height_count
  exact B.rank_four_lone_guard_four_circuit_terminal P N inj wz d u up t i3 (by omega) K0 sp y yl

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
