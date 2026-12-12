import AWGNFourteenthOpposedTwoGuardBothMacrosTerminal
import AWGNContainedFullCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 20000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_both_macros_circuit {m n f h c b : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : c+b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin c→Fin B.b) (Ii : Function.Injective I)
    (S : Fin b→Fin B.b) (Si : Function.Injective S) (sep : ∀ a d,I a≠S d) :
    let p := (P.cov k).pk
    let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.x (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (2+(B.b+f))→R := Fin.addCases (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let T : Fin ((c+1)+1)→Fin (2+(B.b+f)) := Fin.cases (Fin.castAdd (B.b+f) (0:Fin 2))
      (Fin.cases (Fin.castAdd (B.b+f) (1:Fin 2)) (fun d=>Fin.natAdd 2 (Fin.castAdd f (I d))))
    ∀ (J : Fin ((c+1)+1)→Fin (2+(B.b+f))) (a : Fin ((c+1)+1)→R),Function.Injective J →
      (∀ t,g (J t)=0) → (∀ t,0<a t) → coordinates (fun t=>V (J t)) a=(fun _=>0) →
      (∀ t,CoordinateIndependent (fun l=>V (J (omitFamilyIndex t l)))) →
      (∀ t,(∀ l,J l≠t)→∀ l,dot (V (J l)) (V t)=0) →
      (∀ t,∃ l,T l=J t) →
      OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro p V g T J a Ji az ap dep bas out all
  obtain ⟨cov,w,wp,wz,wi⟩ := contained_full_circuit_reindex V J T Ji all a ap dep bas
  have xz : R0.Ω=0 := by
    obtain ⟨a,e⟩ := cov 0
    simpa only [e,T,Fin.cases_zero,g,Fin.addCases_left] using az a
  have pz : p.weight=0 := by
    obtain ⟨a,e⟩ := cov (0:Fin (c+1)).succ
    have p := az a
    rw [e] at p
    simp only [T,Fin.cases_succ,Fin.cases_zero,g,Fin.addCases_left] at p
    exact p
  have v0 : V (T 0)=R0.x := by simp only [T,Fin.cases_zero,V,Fin.addCases_left]
  have v1 : V (T (0:Fin (c+1)).succ)=p.val := by
    simp only [T,Fin.cases_succ,Fin.cases_zero,V,Fin.addCases_left]
    rfl
  have vd d : V (T d.succ.succ)=v (B.D (I d)) := by simp only [T,Fin.cases_succ,V,Fin.addCases_right,Fin.addCases_left]
  let g0 (d : Fin c) := w d.succ.succ
  let r := w (0:Fin (c+1)).succ/w 0
  let u d := g0 d/w 0
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ (wp (0:Fin (c+1)).succ) (wp 0)).2.2.2
  have up d : 0<u d := (dual_positive_quantities_nonzero _ _ (wp d.succ.succ) (wp 0)).2.2.2
  have eq : R0.x=(fun a=> -(r*p.val a+coordinates (fun q=>v (B.D (I q))) u a)) := by
    funext a
    have h := congrFun wz a
    change finSum (fun t=>w t*V (T t) a)=0 at h
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,v0,v1] at h
    simp only [vd] at h
    change w 0*R0.x a+(w (0:Fin (c+1)).succ*p.val a+coordinates (fun q=>v (B.D (I q))) g0 a)=0 at h
    have ne : w 0≠0 := by have h:=wp 0;grind only
    have scale : u=(fun d=>(1/w 0)*g0 d) := funext (fun d=>by dsimp [u];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have a0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ne
    have a1 := AwgnFieldToolkit.div_mul_cancel (a:=w (0:Fin (c+1)).succ) ne
    change r*w 0=w (0:Fin (c+1)).succ at a1
    have z' := congrArg (fun x:R=>x*(1/w 0)) h
    grind only
  have bc : CoordinateIndependent (Fin.cases p.val (fun q=>v (B.D (I q)))) := by
    have eq : (fun q : Fin (c+1)=>V (T q.succ))=Fin.cases p.val (fun q=>v (B.D (I q))) := by
      funext q
      exact Fin.cases (motive:=fun q=>V (T q.succ)=Fin.cases p.val (fun q=>v (B.D (I q))) q) v1 vd q
    exact eq ▸ wi
  have avoid (t : Fin (2+(B.b+f))) (nt : ∀ l,T l≠t) l : J l≠t := by
    obtain ⟨u,e⟩ := all l
    exact fun q=>nt u (e.trans q)
  have outside (t : Fin (2+(B.b+f))) (nt : ∀ l,T l≠t) l : dot (V (T l)) (V t)=0 := by
    obtain ⟨a,e⟩ := cov l
    exact e ▸ out t (avoid t nt) a
  have finY (q : Fin f) l : dot (V (T l)) (y q)=0 := by
    let t := Fin.natAdd 2 (Fin.natAdd B.b q)
    have avo a : J a≠t := by
      intro e
      have h := az a
      rw [e] at h
      simp only [g,t,Fin.addCases_right] at h
      grind only
    obtain ⟨a,e⟩ := cov l
    simpa only [e,t,V,Fin.addCases_right] using out t avo a
  have spare (d : Fin b) l : dot (V (T l)) (v (B.D (S d)))=0 := by
    let t := Fin.natAdd 2 (Fin.castAdd f (S d))
    have avo l : T l≠t := by
      refine Fin.cases (motive:=fun l=>T l≠t) ?_ ?_ l
      · intro e
        have he := congrArg Fin.val e
        change 0=2+(S d).val at he
        omega
      · intro l
        refine Fin.cases (motive:=fun l=>T l.succ≠t) ?_ ?_ l
        · intro e
          have he := congrArg Fin.val e
          change 1=2+(S d).val at he
          omega
        · intro l e
          have he := congrArg Fin.val e
          change 2+(I l).val=2+(S d).val at he
          exact sep l d (Fin.ext (by omega))
    simpa only [t,V,Fin.addCases_right,Fin.addCases_left] using outside t avo l
  exact R0.opposed_two_guard_both_macros_terminal ki kj rank hb qd K0 sp yl xz pz I Ii S Si sep r rp u up eq bc
    (fun a=>by simpa only [v1] using finY a (0:Fin (c+1)).succ)
    (fun d a=>by simpa only [vd] using finY a d.succ.succ)
    (fun d=>by simpa only [v1] using spare d (0:Fin (c+1)).succ)
    (fun a d=>by simpa only [vd] using spare d a.succ.succ)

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
