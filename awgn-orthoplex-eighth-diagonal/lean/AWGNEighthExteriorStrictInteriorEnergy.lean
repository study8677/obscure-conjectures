import AWGNEighthExteriorEnergyLift

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent OriginData IndexedRank orthogBlocks)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1550000 in
theorem eighth_exterior_strict_interior_actual_energy {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C0 : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C0.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R) (T : Nat→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (goodMem : ∀ D,good D→D∈centroidBlocks C0)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (frame : PhysicalMixedFrameTail (centroidCodeScaled X T) W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D)
    (inj : ∀ i j,exteriorSites A B D i=exteriorSites A B D j→i=j)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+4)→R)
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠exteriorSites A B D j)
    (coverage : ∀ i,(∀ j,o i≠exteriorSites A B D j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (α β : Nat→Fin 2→R) (w u : Nat→R)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R)
    (bn : ∀ i,dot (W0 i) q=0) (dn : ∀ i,dot (W0 i) (v D)=0)
    (ab : dot (v (A 0)) (v (B 0))=0)
    (cA cB : R) (cAp : 0<cA) (cBp : 0<cB)
    (opA : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (opB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (c d : R) (cp : 0<c) (dp : 0<d)
    (anti : ∀ j,p j= -(c*q j+d*v D j))
    (inde : CoordinateIndependent (Fin.cases q (fun _ : Fin 1=>v D)))
    (r : CentroidBlock m→Fin (k+1)) (rA : ∀ i,r (A i)=0) (rB : ∀ i,r (B i)=0)
    (rD : r D=0) (rF : ∀ i,r (F i)=i.succ)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x)
    (Fz : ∀ i,f i=(fun _=>0)) :
    let Z := centroidCodeScaled X T
    let hW := frame.2.2.2.2.2.2.2.1
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    RealConverges z 0 →
    EighthPhysicalExteriorRates W hW W0 Z s K A B D α β w u v p q 0 0 →
    normalizedPhysicalPairPacket W hW (fun t i=>Z t (A i)) s α w (v (A 0)) p →
    normalizedPhysicalPairPacket W hW (fun t i=>Z t (B i)) s β u (v (B 0)) q →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  intro Z hW z zl rates packA packB
  have raw := eighth_exterior_interior_full_scores W W0 WL Z o good s K H Q S G sp sL frame
    A B D ag bg dg inj F f fg fd coverage fl α β w u am bm wp up wl ul v p q bn dn ab cA cB cAp cBp opA opB
    c d cp dp anti inde zl rates packA packB
  exact eighth_exterior_raw_certificate_lifts C0 full reg ho X hX T A B D F
    (fun i=>goodMem _ (ag i)) (fun i=>goodMem _ (bg i)) (goodMem _ dg) (fun i=>goodMem _ (fg i))
    r rA rB rD rF φ φ0 φ1 (fun i j=>by have H:=fl i j;rw [Fz i] at H;exact H) raw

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
