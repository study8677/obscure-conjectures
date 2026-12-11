import AWGNPreparedSponsorNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 13000000 in
theorem HistoricalCompactOn.lastRayFromThreePhysicalCoresSix {m n a b c f : Nat}
    {W : Nat→Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (C : Fin (c+1)→CentroidBlock m)
    (J : Fin f→CentroidBlock m)
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (U D T : CentroidBlock m)
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr J (joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v U)))
    {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (sp : ∀ t,0<s t)
    (bg : ∀ i,good (B i)) (bz : ∀ i,ω (B i)=0) (bs : ∀ i j,B i≠J j)
    (β : Fin (b+1)→R) (bp : ∀ i,0<β i) (bd : coordinates (fun i=>v (B i)) β=(fun _=>0))
    (cg : ∀ i,good (C i)) (cz : ∀ i,ω (C i)=0) (cs : ∀ i j,C i≠J j)
    (γ : Fin (c+1)→R) (cp : ∀ i,0<γ i) (cd : coordinates (fun i=>v (C i)) γ=(fun _=>0))
    (dg : good D) (dz : ω D=0) (ds : ∀ i,D≠J i)
    (tg : good T) (tz : ω T=0) (ts : ∀ i,T≠J i)
    (spD : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S (v D))
    (spSep : ∀ i j,spD.atoms i≠J j)
    (tp : 0<dot (v T) (v T)) (tW : ∀ i,dot (W0 i) (v T)=0)
    (tA : ∀ i : Fin a,dot (v (A i.succ)) (v T)=0) (tU : dot (v U) (v T)=0)
    (tB : ∀ i,dot (v (B i)) (v T)=0) (tC : ∀ i,dot (v (C i)) (v T)=0) (tD : dot (v D) (v T)=0)
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i : Fin a,dot (v (A i.succ)) x=0)→
      (∀ i : Fin b,dot (v (B i.succ)) x=0)→(∀ i : Fin c,dot (v (C i.succ)) x=0)→
      dot (v U) x=0→dot (v D) x=0→dot (v T) x=0→x=(fun _=>0)) :
    ∃ c:R,c≤0 ∧ P.val=(fun j=>c*v T j) := by
  let E := joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v U)
  have te j : dot (E j) (v T)=0 := Fin.addCases (motive:=fun j=>dot (E j) (v T)=0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using tA j)
    (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using tU) j
  have kill (x : Fin (n+6)→R) (xw : ∀ i,dot (W0 i) x=0) (xe : ∀ i,dot (E i) x=0)
      (xb : ∀ i,dot (v (B i)) x=0) (xc : ∀ i,dot (v (C i)) x=0)
      (xd : dot (v D) x=0) (xt : dot (v T) x=0) : x=(fun _=>0) :=
    span x xw (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using xe (Fin.castAdd 1 j))
      (fun j=>xb j.succ) (fun j=>xc j.succ)
      (by simpa only [E,joinVectors,Fin.addCases_right] using xe (Fin.natAdd a (0:Fin 1))) xd xt
  exact P.remainingRayOfTwoHistories sp B bg bz bs β bp bd C cg cz cs γ cp cd D T dg dz ds tg tz ts
    spD spSep tp tW te tB tC tD kill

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
