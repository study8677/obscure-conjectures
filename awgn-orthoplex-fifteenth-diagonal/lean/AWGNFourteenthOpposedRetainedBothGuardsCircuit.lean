import AWGNFourteenthOpposedRetainedBothGuardsTerminal
import AWGNContainedFullCircuitReindex
import AWGNFourCoefficientSupport
import AWGNIndexedSimplexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 20000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_retained_both_guards_circuit {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let p := (P.cov k).pk
    let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.x (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (2+(B.b+f))→R := Fin.addCases (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 3→Fin (2+(B.b+f))) (c : Fin 3→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
      (∀ a,I a≠Fin.castAdd (B.b+f) (0:Fin 2)) →
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro p V g I c Ii Iz cp cz ci out notHead
  let Id : Fin 3→Fin (2+(B.b+f)) := Fin.cases (Fin.castAdd (B.b+f) (1:Fin 2))
    (fun d=>Fin.natAdd 2 (Fin.castAdd f (Fin.cast hb.symm d)))
  have Id0 : Id 0=Fin.castAdd (B.b+f) (1:Fin 2) := rfl
  have IdD (d : Fin B.b) : Id ((Fin.cast hb d).succ)=Fin.natAdd 2 (Fin.castAdd f d) := by
    simp only [Id,Fin.cases_succ]
    have h : Fin.cast hb.symm (Fin.cast hb d)=d := Fin.ext rfl
    rw [h]
  have inc a : ∃ b,Id b=I a := by
    have e : ∀ t, t=I a→∃ b,Id b=I a := by
      intro t
      refine Fin.addCases (motive:=fun t=>t=I a→∃ b,Id b=I a) ?_ ?_ t
      · intro u eq
        have h : u=0 ∨ u=1 := (by decide : ∀ x : Fin 2,x=0 ∨ x=1) u
        rcases h with rfl|rfl
        · exact (notHead a eq.symm).elim
        · exact ⟨0,Id0.trans eq⟩
      · intro t
        refine Fin.addCases (motive:=fun t=>Fin.natAdd 2 t=I a→∃ b,Id b=I a) ?_ ?_ t
        · exact fun d eq=>⟨(Fin.cast hb d).succ,(IdD d).trans eq⟩
        · intro d eq
          have z:=Iz a
          rw [←eq] at z
          simp only [g,Fin.addCases_right] at z
          grind only
    exact e _ rfl
  obtain ⟨cov,b,bp,bz,_⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have pz : p.weight=0 := by
    obtain ⟨a,he⟩ := cov 0
    have z := Iz a
    rw [he,Id0] at z
    simp only [g,Fin.addCases_left] at z
    exact z
  have e0 : V (Id 0)=p.val := by
    simp only [Id0,V,Fin.addCases_left]
    rfl
  have ed (d : Fin B.b) : V (Id ((Fin.cast hb d).succ))=v (B.D d) := by
    simp only [IdD,V,Fin.addCases_right,Fin.addCases_left]
  let g0 : Fin B.b→R := fun a=>b ((Fin.cast hb a).succ)
  let u : Fin B.b→R := fun a=>g0 a/b 0
  have up a : 0<u a := (dual_positive_quantities_nonzero _ _ (bp ((Fin.cast hb a).succ)) (bp 0)).2.2.2
  have eq : p.val=(fun a=> -(coordinates (fun q=>v (B.D q)) u a)) := by
    funext a
    have h := congrFun bz a
    change finSum (fun t=>b t*V (Id t) a)=0 at h
    rw [AwgnFieldProjection.finSum_succ] at h
    change b 0*V (Id 0) a+finSum (fun t : Fin 2=>b t.succ*V (Id t.succ) a)=0 at h
    rw [e0] at h
    have y : finSum (fun t : Fin 2=>b t.succ*V (Id t.succ) a)=coordinates (fun q=>v (B.D q)) g0 a := by
      have F : (fun t : Fin 2=>b t.succ*V (Id t.succ) a)=
        (fun t : Fin 2=>g0 (Fin.cast hb.symm t)*v (B.D (Fin.cast hb.symm t)) a) := by
        funext t
        have hh : Fin.cast hb (Fin.cast hb.symm t)=t := Fin.ext rfl
        have d := ed (Fin.cast hb.symm t)
        rw [hh] at d
        simp only [g0,hh,d]
      rw [F]
      exact finSum_cast_real hb.symm (fun d=>g0 d*v (B.D d) a)
    rw [y] at h
    have ne : b 0≠0 := by have h:=bp 0;grind only
    have scale : u=(fun d=>(1/b 0)*g0 d) := funext (fun d=>by dsimp [u];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have a0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ne
    have z' := congrArg (fun x:R=>x*(1/b 0)) h
    grind only
  have outside (a : Fin f) (b : Fin 3) : dot (V (Id b)) (y a)=0 := by
    let fidx := Fin.natAdd 2 (Fin.natAdd B.b a)
    have sep l : I l≠fidx := by
      intro h
      have h' := Iz l
      rw [h] at h'
      simp only [fidx,g,Fin.addCases_right] at h'
      grind only
    obtain ⟨l,he⟩ := cov b
    have v := out fidx sep l
    simpa only [he,fidx,V,Fin.addCases_right] using v
  have gx d : dot (v (B.D d)) R0.x=0 := by
    let t := Fin.castAdd (B.b+f) (0:Fin 2)
    obtain ⟨l,he⟩ := cov ((Fin.cast hb d).succ)
    have e : V t=R0.x := by simp only [V,t,Fin.addCases_left,Fin.cases_zero]
    simpa only [e,he,ed] using out t notHead l
  exact R0.opposed_retained_both_guards_terminal ki kj rank hb qd K0 sp yl iz jz r rp opp pz u up eq gx
    (fun d a=>by simpa only [ed] using outside a ((Fin.cast hb d).succ))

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
