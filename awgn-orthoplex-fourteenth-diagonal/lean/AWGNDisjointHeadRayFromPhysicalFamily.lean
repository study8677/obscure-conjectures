import AWGNPreparedSponsorNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

theorem HistoricalCompactOn.remainingRayOfStableFamily {m n d a h q : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (sp : ∀ t,0<s t)
    (arity : Fin q→Nat)
    (B : (i : Fin q)→Fin (arity i)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (bz : ∀ i j,ω (B i j)=0) (bs : ∀ i j k,B i j≠A k)
    (β : (i : Fin q)→Fin (arity i)→R) (bp : ∀ i j,0<β i j)
    (bd : ∀ i,coordinates (fun j=>v (B i j)) (β i)=(fun _=>0))
    (D T : CentroidBlock m) (dg : good D) (dz : ω D=0) (ds : ∀ i,D≠A i)
    (tg : good T) (tz : ω T=0) (ts : ∀ i,T≠A i)
    (spD : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S (v D))
    (spSep : ∀ i j,spD.atoms i≠A j)
    (tp : 0<dot (v T) (v T)) (tW : ∀ i,dot (W0 i) (v T)=0) (tE : ∀ i,dot (E i) (v T)=0)
    (tB : ∀ i j,dot (v (B i j)) (v T)=0)
    (tD : dot (v D) (v T)=0)
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→dot (v D) x=0→dot (v T) x=0→x=(fun _=>0)) :
    ∃ c:R,c≤0 ∧ P.val=(fun j=>c*v T j) := by
  have zero := P.noReturnFromSponsor sp (v D) spD spSep (P.polar D dg ds dz)
  have hB i := P.orthogonalPositiveCore (B i) (bg i) (bz i) (bs i) (β i) (bp i) (bd i)
  let coeff := dot (v T) P.val / dot (v T) (v T)
  have cn : coeff≤0 := by
    have pn := P.polar T tg ts tz
    have pp := AwgnFieldToolkit.mul_nonneg (show 0≤ -dot (v T) P.val by grind only)
      (le_of_lt (inverse_positive_of_positive _ tp))
    dsimp [coeff];grind only
  let x := fun j=>P.val j + (-coeff)*v T j
  have form y : dot y x=dot y P.val+(-coeff)*dot y (v T) := by
    unfold x
    rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real]
  have kills y (py : dot y P.val=0) (ty : dot y (v T)=0) : dot y x=0 := by
    rw [form,py,ty,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero]
  have tx : dot (v T) x=0 := by
    have e := AwgnFieldToolkit.div_mul_cancel (a:=dot (v T) P.val) (show dot (v T) (v T)≠0 by grind only)
    rw [form]
    change coeff*dot (v T) (v T)=dot (v T) P.val at e
    rw [←e];grind only
  have xx := span x (fun i=>kills _ (P.orthW i) (tW i)) (fun i=>kills _ (P.orthE i) (tE i))
    (fun i j=>kills _ (hB i j) (tB i j)) (kills _ zero tD) tx
  refine ⟨coeff,cn,?_⟩
  funext j
  have H := congrFun xx j
  change P.val j + (-coeff)*v T j=0 at H
  grind only

set_option maxHeartbeats 13000000 in
theorem HistoricalCompactOn.lastRayFromPhysicalFamily {m n d a f q : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    (A : Fin (a+1)→CentroidBlock m)
    (arity : Fin q→Nat) (B : (i : Fin q)→Fin (arity i+1)→CentroidBlock m)
    (J : Fin f→CentroidBlock m)
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (U D T : CentroidBlock m)
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr J (joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v U)))
    {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (sp : ∀ t,0<s t)
    (bg : ∀ i j,good (B i j)) (bz : ∀ i j,ω (B i j)=0) (bs : ∀ i j k,B i j≠J k)
    (β : (i : Fin q)→Fin (arity i+1)→R) (bp : ∀ i j,0<β i j)
    (bd : ∀ i,coordinates (fun j=>v (B i j)) (β i)=(fun _=>0))
    (dg : good D) (dz : ω D=0) (ds : ∀ i,D≠J i)
    (tg : good T) (tz : ω T=0) (ts : ∀ i,T≠J i)
    (spD : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S (v D))
    (spSep : ∀ i j,spD.atoms i≠J j)
    (tp : 0<dot (v T) (v T)) (tW : ∀ i,dot (W0 i) (v T)=0)
    (tA : ∀ i : Fin a,dot (v (A i.succ)) (v T)=0) (tU : dot (v U) (v T)=0)
    (tB : ∀ i j,dot (v (B i j)) (v T)=0) (tD : dot (v D) (v T)=0)
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i : Fin a,dot (v (A i.succ)) x=0)→
      (∀ i (j : Fin (arity i)),dot (v (B i j.succ)) x=0)→
      dot (v U) x=0→dot (v D) x=0→dot (v T) x=0→x=(fun _=>0)) :
    ∃ c:R,c≤0 ∧ P.val=(fun j=>c*v T j) := by
  let E := joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v U)
  have te j : dot (E j) (v T)=0 := Fin.addCases (motive:=fun j=>dot (E j) (v T)=0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using tA j)
    (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using tU) j
  have kill (x : Fin d→R) (xw : ∀ i,dot (W0 i) x=0) (xe : ∀ i,dot (E i) x=0)
      (xb : ∀ i j,dot (v (B i j)) x=0)
      (xd : dot (v D) x=0) (xt : dot (v T) x=0) : x=(fun _=>0) :=
    span x xw (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using xe (Fin.castAdd 1 j))
      (fun i j=>xb i j.succ)
      (by simpa only [E,joinVectors,Fin.addCases_right] using xe (Fin.natAdd a (0:Fin 1))) xd xt
  exact P.remainingRayOfStableFamily sp (fun i=>arity i+1) B bg bz bs β bp bd D T dg dz ds tg tz ts
    spD spSep tp tW te tB tD kill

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
