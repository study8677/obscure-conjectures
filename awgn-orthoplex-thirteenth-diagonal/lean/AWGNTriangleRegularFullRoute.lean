import AWGNTriangleRegularHistoricalPacket
import AWGNMultistageRegularFullActivationLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem triangle_regular_full_activation {m n r k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun j=>W t (p j)))
    (A : Fin 3→CentroidBlock m) (B : Fin 2→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+4)→R) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠Fin.addCases A B j) (cover : ∀ i,(∀ j,o i≠Fin.addCases A B j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0)
    (α lam : Nat→Fin 3→R) (den LA : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (LA0 : ∀ t,0≤LA t) (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (dp : ∀ t,0<den t)
    (v : CentroidBlock m→Fin (n+4)→R) (x : Fin (n+4)→R) (l : Fin 3→R)
    (lp : ∀ i,0<l i) (ll : ∀ i,RealConverges (fun t=>lam t i) (l i))
    (lamP : ∀ t i,0<lam t i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (xp : 0<dot x x) (xn : ∀ i,dot (W0 i) x=0) (c : Fin 2→R) (cp : ∀ i,0<c i)
    (anti : x=(fun j=> -(coordinates (fun i=>v (B i)) c j))) :
    let E := fun i : Fin 2=>v (A i.succ)
    let V := fun i=>v (B i)
    let Head := joinVectors E V
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun j=>W t (p j)) (hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    CoordinateIndependent Head → (∀ i j,dot (W0 i) (Head j)=0) → (∀ i j,dot (Head i) (f j)=0) →
    (∀ t i,α t i=lam t i*inv t (A i)/den t) →
    (∀ i j,RealConverges (fun t=>inv t (A i)*Z t (A i) j) (v (A i) j)) →
    (∀ i j,RealConverges (fun t=>inv t (B i)*Z t (B i) j) (v (B i) j)) →
    (∀ i,RealConverges (fun t=>inv t (B i)) 0) →
    RealConverges q 0 →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (B i))) (fun t=>dot (P t) (Z t (B i))) K) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ θ : Nat→Fin 5→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (Fin.addCases A B i)) (θ t)) (fun i=>Z (σ t) (F i))) := by
  intro E V Head inv U P q EI EW fH de Araw Braw BL qL pL rel
  obtain ⟨σ,ss,g,D,gp,gap,sw,sR,DL,Droom,qX,deficit,edges,coarse⟩ :=
    triangle_regular_historical_packet W W0 WL Z o good s K H Q S G frame p hp A B ag bg
      α lam den LA ap am LA0 major shr dp v x l lp ll lamP lm lz xp xn de Araw Braw BL qL pL rel
  let ST := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h σ ss
  let FR := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss frame
  have sg i : good (Fin.addCases A B i) := Fin.addCases (motive:=fun i=>good (Fin.addCases A B i))
    (fun j=>by simpa only [Fin.addCases_left] using ag j) (fun j=>by simpa only [Fin.addCases_right] using bg j) i
  obtain ⟨J,T,θ,tp,tm,target⟩ := multistage_regular_full_activation_from_lower
    (a:=3) (h:=2) (b:=2) rfl (fun t=>W (σ t)) W0 WI (fun i j=>ST _ _ (WL i j))
    E V EI EW (fun t=>Z (σ t)) o good A B sg dist F f fg fd cover (fun i j=>ST _ _ (fl i j)) fW fH
    (fun t=>s (σ t)) g (fun t=>q (σ t)) g (fun _=>1) K H Q S G FR K0 (fun t=>sp _)
    gp gp (fun _=>compact_weight_positive _ _) (fun _=>by grind only)
    (fun _=>by simp only [Lean.Grind.Semiring.mul_one]) (ST _ _ sL) (ST _ _ qL) sw
    (by simpa only [Lean.Grind.Semiring.mul_one] using ST _ _ sL) gap (fun t=>α (σ t)) D
    (fun t=>ap _) (fun t=>am _) Droom x c (fun i=> -(dot x (V i))) cp anti DL
    (fun i j=>ST _ _ (Braw i j)) (fun i=>ST _ _ (BL i)) qX deficit sR
    (fun i j _=>Or.inl (edges i j))
    (fun i=>Or.inl ⟨(fun t=>LA (σ t)),(fun t=>LA0 _),
      (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using major (σ t) i),coarse⟩)
  refine ⟨(fun t=>σ (t+T+J)),?_,θ,(fun t i=>le_of_lt (tp t i)),tm,target⟩
  intro t
  have h := ss (t+T+J)
  change σ (t+T+J)<σ (t+1+T+J)
  rwa [show t+1+T+J=t+T+J+1 by omega]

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
