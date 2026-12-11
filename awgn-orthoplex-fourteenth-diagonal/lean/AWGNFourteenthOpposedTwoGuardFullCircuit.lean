import AWGNFourteenthOpposedTwoGuardFullTerminal
import AWGNContainedFullCircuitReindex
import AWGNFourCoefficientSupport
import AWGNIndexedSimplexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 20000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_full_circuit {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let p := (P.cov k).pk
    let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.x (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (2+(B.b+f))→R := Fin.addCases (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 4→Fin (2+(B.b+f))) (c : Fin 4→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
      OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro p V g I c Ii Iz cp cz ci out
  let Id : Fin 4→Fin (2+(B.b+f)) := fun a=>⟨a.val,by have h:=a.isLt;omega⟩
  have Id0 : Id 0=Fin.castAdd (B.b+f) (0:Fin 2) := Fin.ext rfl
  have Id1 : Id 1=Fin.castAdd (B.b+f) (1:Fin 2) := Fin.ext rfl
  have IdD (d : Fin B.b) : Id ((Fin.cast hb d).succ.succ)=Fin.natAdd 2 (Fin.castAdd f d) := Fin.ext (by change (d.val+1)+1=2+d.val;omega)
  have vn (a : Fin (2+(B.b+f))) : g a=0→a.val<4 := by
    refine Fin.addCases (motive:=fun a=>g a=0→a.val<4) ?_ ?_ a
    · intro u _
      have h:=u.isLt
      change u.val<4
      omega
    · intro u
      refine Fin.addCases (motive:=fun u=>g (Fin.natAdd 2 u)=0→(Fin.natAdd 2 u).val<4) ?_ ?_ u
      · intro d _
        have h:=d.isLt
        change 2+d.val<4
        omega
      · intro l h
        simp only [g,Fin.addCases_right] at h
        grind only
  have inc a : ∃ b,Id b=I a := ⟨⟨(I a).val,vn _ (Iz a)⟩,Fin.ext rfl⟩
  obtain ⟨cov,b,bp,bz,bi⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have iz0 : R0.Ω=0 := by
    obtain ⟨a,he⟩ := cov 0
    simpa only [he,Id0,g,Fin.addCases_left,Fin.cases_zero] using Iz a
  have iz1 : p.weight=0 := by
    obtain ⟨a,he⟩ := cov 1
    have z := Iz a
    rw [he,Id1] at z
    simp only [g,Fin.addCases_left] at z
    exact z
  have e0 : V (Id 0)=R0.x := by simp only [Id0,V,Fin.addCases_left,Fin.cases_zero]
  have e1 : V (Id 1)=p.val := by
    simp only [Id1,V,Fin.addCases_left]
    rfl
  have ed (d : Fin B.b) : V (Id ((Fin.cast hb d).succ.succ))=v (B.D d) := by
    simp only [IdD,V,Fin.addCases_right,Fin.addCases_left]
  let g0 : Fin B.b→R := fun a=>b ((Fin.cast hb a).succ.succ)
  let r : R := b 1/b 0
  let u : Fin B.b→R := fun a=>g0 a/b 0
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ (bp 1) (bp 0)).2.2.2
  have up a : 0<u a := (dual_positive_quantities_nonzero _ _ (bp ((Fin.cast hb a).succ.succ)) (bp 0)).2.2.2
  have eq : R0.x=(fun a=> -(r*p.val a+coordinates (fun q=>v (B.D q)) u a)) := by
    funext a
    have h := congrFun bz a
    change finSum (fun t=>b t*V (Id t) a)=0 at h
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ] at h
    change b 0*V (Id 0) a+(b 1*V (Id 1) a+finSum (fun t : Fin 2=>b t.succ.succ*V (Id t.succ.succ) a))=0 at h
    rw [e0,e1] at h
    have y : finSum (fun t : Fin 2=>b t.succ.succ*V (Id t.succ.succ) a)=coordinates (fun q=>v (B.D q)) g0 a := by
      have F : (fun t : Fin 2=>b t.succ.succ*V (Id t.succ.succ) a)=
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
    have a1 := AwgnFieldToolkit.div_mul_cancel (a:=b 1) ne
    change r*b 0=b 1 at a1
    have z' := congrArg (fun x:R=>x*(1/b 0)) h
    grind only
  let hcast : B.b+1=3 := by omega
  let F0 : Fin 3→Fin (n+7)→R := fun q=>V (Id q.succ)
  have bi0 : CoordinateIndependent F0 := bi
  have e : (fun q : Fin (B.b+1)=>F0 (Fin.cast hcast q))=Fin.cases p.val (fun q=>v (B.D q)) := by
    funext q
    refine Fin.cases (motive:=fun q=>F0 (Fin.cast hcast q)=Fin.cases p.val (fun q=>v (B.D q)) q) ?_ ?_ q
    · exact e1
    · intro d
      have h : (Fin.cast hcast d.succ).succ=(Fin.cast hb d).succ.succ := Fin.ext rfl
      change V (Id (Fin.cast hcast d.succ).succ)=v (B.D d)
      rw [h]
      exact ed d
  have bc : CoordinateIndependent (Fin.cases p.val (fun q=>v (B.D q))) :=
    e ▸ independent_rows_cast hcast F0 bi0
  have outside (a : Fin f) (b : Fin 4) : dot (V (Id b)) (y a)=0 := by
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
  exact R0.opposed_two_guard_full_terminal ki kj rank hb qd K0 sp yl iz0 iz1 r rp u up eq bc
    (fun a=>by simpa only [e1] using outside a 1) (fun d a=>by simpa only [ed] using outside a ((Fin.cast hb d).succ.succ))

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
