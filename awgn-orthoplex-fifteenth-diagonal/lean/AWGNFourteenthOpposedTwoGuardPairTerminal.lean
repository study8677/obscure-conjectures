import AWGNFourteenthOpposedHeadOneGuardTerminal
import AWGNFourteenthOpposedRetainedOneGuardTerminal
import AWGNFourteenthOpposedTwoGuardPairOnly
import AWGNContainedFullCircuitReindex
import AWGNTwelfthMixedCircuitCanonicalSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_pair_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistorySeven H)
    (ki : k≠i) (kj : k≠j)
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
    ∀ (I : Fin 2→Fin (2+(B.b+f))) (c : Fin 2→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
      (∃ t,(I t).val<2) → ¬((∃ t,(I t).val=0) ∧ (∃ t,(I t).val=1)) →
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro p V g I c Ii Iz cp cz ci out someMacro notBoth
  obtain ⟨a,al⟩ := someMacro
  let j0 : Fin 2 := ⟨(I a).val,al⟩
  have aj : I a=Fin.castAdd (B.b+f) j0 := Fin.ext rfl
  let b : Fin 2 := if a=0 then 1 else 0
  have ab : a≠b := by
    have h : a=0 ∨ a=1 := (by decide : ∀ a : Fin 2,a=0 ∨ a=1) a
    rcases h with rfl|rfl <;> decide
  have pair (t : Fin 2) : t=a ∨ t=b := by
    have tab : ∀ (x y z : Fin 2),x≠y→z=x ∨ z=y := by decide
    exact tab a b t ab
  have b0 : ¬(I b).val<2 := by
    intro bl
    let v0 : Fin 2 := ⟨(I b).val,bl⟩
    have ne : j0≠v0 := fun e=>ab (Ii (Fin.ext (congrArg (fun j : Fin 2=>j.val) e)))
    have tab : ∀ (x y : Fin 2),x≠y→(x.val=0 ∧ y.val=1) ∨ (y.val=0 ∧ x.val=1) := by decide
    rcases tab j0 v0 ne with ⟨p,q⟩|⟨p,q⟩
    · exact notBoth ⟨⟨a,p⟩,⟨b,q⟩⟩
    · exact notBoth ⟨⟨b,p⟩,⟨a,q⟩⟩
  have bd : ∃ d : Fin B.b,I b=Fin.natAdd 2 (Fin.castAdd f d) := by
    have S : ∀ t,t=I b→∃ d : Fin B.b,I b=Fin.natAdd 2 (Fin.castAdd f d) := by
      intro t
      refine Fin.addCases (motive:=fun t=>t=I b→∃ d : Fin B.b,I b=Fin.natAdd 2 (Fin.castAdd f d)) ?_ ?_ t
      · intro t he
        apply (b0 ?_).elim
        rw [←he]
        exact t.isLt
      · intro t
        refine Fin.addCases (motive:=fun t=>Fin.natAdd 2 t=I b→∃ d : Fin B.b,I b=Fin.natAdd 2 (Fin.castAdd f d)) ?_ ?_ t
        · exact fun d e=>⟨d,e.symm⟩
        · intro t he
          have z := Iz b
          rw [←he] at z
          simp only [g,Fin.addCases_right] at z
          grind only
    exact S _ rfl
  obtain ⟨d,bd⟩ := bd
  let l0 : Fin B.b := Fin.cast hb.symm 0
  let l1 : Fin B.b := Fin.cast hb.symm 1
  have ne : l0≠l1 := fun e=>(by decide : (0:Fin 2)≠1) (Fin.ext (congrArg (fun a : Fin B.b=>a.val) e))
  have other : ∃ l : Fin B.b,d≠l := by
    by_cases e : d=l0
    · exact ⟨l1,fun h=>ne (e.symm.trans h)⟩
    · exact ⟨l0,e⟩
  obtain ⟨l,dl⟩ := other
  let Id : Fin 2→Fin (2+(B.b+f)) := Fin.cases (Fin.castAdd (B.b+f) j0)
    (fun _=>Fin.natAdd 2 (Fin.castAdd f d))
  have h0 : Id 0=I a := aj.symm
  have h1 : Id 1=I b := bd.symm
  have inc t : ∃ j,Id j=I t := by
    rcases pair t with rfl|rfl
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
  obtain ⟨cov,z,zp,zz,_⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have e1 : V (Id 1)=v (B.D d) := by
    rw [h1,bd]
    simp only [V,Fin.addCases_right,Fin.addCases_left]
  have pairCancel : PositivePairCancellation (V (Id 0)) (v (B.D d)) := by
    refine ⟨z 0,z 1,zp 0,zp 1,?_⟩
    intro u
    have h := congrFun zz u
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    change z 0*V (Id 0) u+z 1*V (Id 1) u=0 at h
    rwa [e1] at h
  obtain ⟨t,tp,te⟩ := positive_pair_ratio pairCancel
  have balance : V (Id 0)=(fun a=> -(t*v (B.D d) a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (te a))
  have w0 : g (Id 0)=0 := h0 ▸ Iz a
  have outside (x : Fin (2+(B.b+f))) (no : ∀ b,Id b≠x) z : dot (V (Id z)) (V x)=0 := by
    obtain ⟨u,he⟩ := cov z
    have neq j : I j≠x := by obtain ⟨l,e⟩ := inc j; exact fun h=>no l (e.trans h)
    exact he ▸ out x neq u
  have gy a : dot (v (B.D d)) (y a)=0 := by
    let t := Fin.natAdd 2 (Fin.natAdd B.b a)
    have no b : Id b≠t := by
      intro he
      obtain ⟨u,hu⟩ := cov b
      have z := Iz u
      rw [hu,he] at z
      simp only [g,t,Fin.addCases_right] at z
      grind only
    simpa only [e1,t,V,Fin.addCases_right] using outside t no 1
  have gg : dot (v (B.D d)) (v (B.D l))=0 := by
    let t := Fin.natAdd 2 (Fin.castAdd f l)
    have no b : Id b≠t := by
      have h : b=0 ∨ b=1 := (by decide : ∀ b : Fin 2,b=0 ∨ b=1) b
      rcases h with rfl|rfl
      · intro he
        have v := congrArg (fun x : Fin (2+(B.b+f))=>x.val) he
        change j0.val=2+l.val at v
        have h:=j0.isLt
        omega
      · intro he
        have v := congrArg (fun x : Fin (2+(B.b+f))=>x.val) he
        change 2+d.val=2+l.val at v
        exact dl (Fin.ext (by omega))
    simpa only [e1,t,V,Fin.addCases_right,Fin.addCases_left] using outside t no 1
  have headOrCover : j0=0 ∨ j0=1 := (by decide : ∀ b : Fin 2,b=0 ∨ b=1) j0
  rcases headOrCover with e|e
  · have hx : V (Id 0)=R0.x := by simp only [Id,Fin.cases_zero,e,V,Fin.addCases_left]
    have xz : R0.Ω=0 := by simpa only [Id,Fin.cases_zero,e,g,Fin.addCases_left] using w0
    let o := Fin.castAdd (B.b+f) (1:Fin 2)
    have no b : Id b≠o := by
      have h : b=0 ∨ b=1 := (by decide : ∀ b : Fin 2,b=0 ∨ b=1) b
      rcases h with rfl|rfl
      · intro he
        have v := congrArg (fun x : Fin (2+(B.b+f))=>x.val) he
        change j0.val=1 at v
        rw [e] at v
        contradiction
      · intro he
        have v := congrArg (fun x : Fin (2+(B.b+f))=>x.val) he
        change 2+d.val=1 at v
        omega
    have go : V o=p.val := rfl
    exact R0.opposed_head_one_guard_terminal oldG ki kj rank d l dl qd iz jz r rp opp K0 sp yl
      xz t tp (by simpa only [hx] using balance) (by simpa only [e1,go] using outside o no 1) gg gy
  · have hx : V (Id 0)=p.val := by
      simp only [Id,Fin.cases_zero,e,V,Fin.addCases_left]
      rfl
    have pz : p.weight=0 := by
      simp only [Id,Fin.cases_zero,e,g,Fin.addCases_left] at w0
      exact w0
    let o := Fin.castAdd (B.b+f) (0:Fin 2)
    have no b : Id b≠o := by
      have h : b=0 ∨ b=1 := (by decide : ∀ b : Fin 2,b=0 ∨ b=1) b
      rcases h with rfl|rfl
      · intro he
        have v := congrArg (fun x : Fin (2+(B.b+f))=>x.val) he
        change j0.val=0 at v
        rw [e] at v
        contradiction
      · intro he
        have v := congrArg (fun x : Fin (2+(B.b+f))=>x.val) he
        change 2+d.val=0 at v
        omega
    have go : V o=R0.x := rfl
    exact R0.opposed_retained_one_guard_terminal ki kj rank d l dl qd K0 sp yl iz jz r rp opp
      pz t tp (by simpa only [hx] using balance) (by simpa only [e1,go] using outside o no 1) gg gy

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
