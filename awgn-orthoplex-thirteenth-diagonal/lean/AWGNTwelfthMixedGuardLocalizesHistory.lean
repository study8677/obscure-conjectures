import AWGNTwelfthMixedCircuitCanonicalSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent finSum)

set_option maxHeartbeats 15000000 in
theorem FirstMixedGuardFamilyPacket.guard_circuit_localizes_history {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I) (ii : Function.Injective I) (e : Fin B.b)
    (remain : R0.remainingGuardCircuit e) :
    B.opposed_two_macros P ∨ B.hasOneOriginalGuardTriple P ∨
    (∃ u : Fin 2,(P.cov (I u)).pk.weight=0 ∧ PositivePairCancellation (P.cov (I u)).pk.val (v (B.D e))) ∨
    (R0.Ω=0 ∧ PositivePairCancellation R0.x (v (B.D e))) ∨
    (∃ u : Fin 2,R0.Ω=0 ∧ (P.cov (I u)).pk.weight=0 ∧ PositivePairCancellation R0.x (P.cov (I u)).pk.val) ∨
    ∃ u : Fin 2,R0.Ω=0 ∧ (P.cov (I u)).pk.weight=0 ∧ PositiveTripleCancellation R0.x (P.cov (I u)).pk.val (v (B.D e)) ∧
      (∀ k,k≠u→(P.cov (I k)).pk.val=(fun _=>0)) ∧ ∀ a,y a=(fun _=>0) := by
  obtain ⟨_rel,z,b,_size,J,L,Ji,_Li,Jz,Lp,cover,a,S,c,Si,cp,cz,bas,_outsideY,_outsideX,shape⟩ := remain
  let p := fun u=>(P.cov (I u)).pk
  let A : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun u=>(p u).weight) (fun _ : Fin f=>1))
  let V : Fin ((2+f)+1)→Fin (n+6)→R := Fin.cases R0.x (Fin.addCases (fun u=>(p u).val) y)
  let uv := fun u : Fin 2=>(Fin.castAdd f u).succ
  let fv := fun u : Fin f=>(Fin.natAdd 2 u).succ
  let G := v (B.D e)
  have wi u : A (J u)=0 := Jz u
  have wp u : 0<A (L u) := Lp u
  have ki u : J u=0 ∨ ∃ a : Fin 2,J u=uv a := by
    have test w : A w=0→w=0 ∨ ∃ a : Fin 2,w=uv a := by
      refine Fin.cases (motive:=fun w=>A w=0→w=0 ∨ ∃ a : Fin 2,w=uv a) (fun _=>Or.inl rfl) ?_ w
      intro w
      refine Fin.addCases (motive:=fun w=>A w.succ=0→w.succ=0 ∨ ∃ a : Fin 2,w.succ=uv a) ?_ ?_ w
      · exact fun a _=>Or.inr ⟨a,rfl⟩
      · intro a z
        have Z : (1:R)=0 := by simpa only [A,Fin.cases_succ,Fin.addCases_right] using z
        grind only
    exact test (J u) (wi u)
  rcases shape with ha|⟨ha,⟨l,lg⟩,yz,surj⟩
  · subst a
    rcases one_guard_positive_pair_support G (fun u=>V (J u)) S Si c cp cz with ⟨a,b,ab,_,pair⟩|⟨a,_,_,pair⟩
    · have ne : J a≠J b := fun e=>ab (Ji e)
      rcases ki a with xa|⟨u,xu⟩ <;> rcases ki b with xb|⟨w,xw⟩
      · exact (ne (xa.trans xb.symm)).elim
      · have az : R0.Ω=0 := by simpa only [xa,A,Fin.cases_zero] using wi a
        have bz : (p w).weight=0 := by simpa only [xw,A,uv,Fin.cases_succ,Fin.addCases_left] using wi b
        have pq : PositivePairCancellation R0.x (p w).val := by
          simpa only [xa,xw,V,uv,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] using pair
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w,az,bz,pq⟩))))
      · have az : (p u).weight=0 := by simpa only [xu,A,uv,Fin.cases_succ,Fin.addCases_left] using wi a
        have bz : R0.Ω=0 := by simpa only [xb,A,Fin.cases_zero] using wi b
        obtain ⟨α,β,ap,bp,rel⟩ := pair
        have eq j : β*R0.x j+α*(p u).val j=0 := by
          have H := rel j
          simp only [xu,xb,V,uv,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] at H
          grind only
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,bz,az,β,α,bp,ap,eq⟩))))
      · have az : (p u).weight=0 := by simpa only [xu,A,uv,Fin.cases_succ,Fin.addCases_left] using wi a
        have bz : (p w).weight=0 := by simpa only [xw,A,uv,Fin.cases_succ,Fin.addCases_left] using wi b
        have pq : PositivePairCancellation (p u).val (p w).val := by
          simpa only [xu,xw,V,uv,Fin.cases_succ,Fin.addCases_left] using pair
        obtain ⟨r,rp,eq⟩ := positive_pair_ratio pq
        have IW : I u≠I w := fun e=>ne (xu.trans ((congrArg uv (ii e)).trans xw.symm))
        exact Or.inl ⟨I u,I w,r,IW,az,bz,rp,eq⟩
    · rcases ki a with h|⟨u,hu⟩
      · have az : R0.Ω=0 := by simpa only [h,A,Fin.cases_zero] using wi a
        have pq : PositivePairCancellation R0.x G := by simpa only [h,V,Fin.cases_zero] using pair
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨az,pq⟩)))
      · have az : (p u).weight=0 := by simpa only [hu,A,uv,Fin.cases_succ,Fin.addCases_left] using wi a
        have pq : PositivePairCancellation (p u).val G := by simpa only [hu,V,uv,Fin.cases_succ,Fin.addCases_left] using pair
        exact Or.inr (Or.inr (Or.inl ⟨u,az,pq⟩))
  · subst a
    obtain ⟨a,b,ab,_,_,tri,ti⟩ := one_guard_positive_triple_support G (fun u=>V (J u)) S Si c cp l lg cz bas
    have ne : J a≠J b := fun e=>ab (Ji e)
    have some (u : Fin z) : u=a ∨ u=b := by
      have le := fin_surjective_length_le S surj
      have nz : z≤2 := by omega
      by_cases h1 : u=a
      · exact Or.inl h1
      by_cases h2 : u=b
      · exact Or.inr h2
      have m : u.val≠a.val := fun e=>h1 (Fin.ext e)
      have n : u.val≠b.val := fun e=>h2 (Fin.ext e)
      have k : a.val≠b.val := fun e=>ab (Fin.ext e)
      have hu:=u.isLt
      have ha:=a.isLt
      have hb:=b.isLt
      omega
    have all w (qa : w≠J a) (qb : w≠J b) : V w=(fun _=>0) := by
      rcases cover w with ⟨u,e⟩|⟨u,e⟩
      · rcases some u with rfl|rfl
        · exact (qa e.symm).elim
        · exact (qb e.symm).elim
      · rw [←e]
        exact yz u
    have fzero (a' : Fin f) : y a'=(fun _=>0) := by
      have no u : fv a'≠J u := by
        intro e
        have q := wi u
        rw [←e] at q
        have z : (1:R)=0 := by simpa only [fv,A,Fin.cases_succ,Fin.addCases_right] using q
        grind only
      simpa only [fv,V,Fin.cases_succ,Fin.addCases_right] using all (fv a') (no a) (no b)
    have uvI : Function.Injective uv := fun a b e=>Fin.ext (by
      have h:=congrArg Fin.val e
      change a.val+1=b.val+1 at h
      omega)
    have uvn u : uv u≠0 := Fin.succ_ne_zero _
    rcases ki a with xa|⟨u,xu⟩ <;> rcases ki b with xb|⟨w,xw⟩
    · exact (ne (xa.trans xb.symm)).elim
    · have az : R0.Ω=0 := by simpa only [xa,A,Fin.cases_zero] using wi a
      have bz : (p w).weight=0 := by simpa only [xw,A,uv,Fin.cases_succ,Fin.addCases_left] using wi b
      have tr : PositiveTripleCancellation R0.x (p w).val G := by
        simpa only [xa,xw,V,uv,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] using tri
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w,az,bz,tr,?_,fzero⟩))))
      intro k no
      have h := all (uv k) (fun e=>uvn k (e.trans xa)) (fun e=>no (uvI (e.trans xw)))
      simpa only [V,uv,Fin.cases_succ,Fin.addCases_left] using h
    · have az : (p u).weight=0 := by simpa only [xu,A,uv,Fin.cases_succ,Fin.addCases_left] using wi a
      have bz : R0.Ω=0 := by simpa only [xb,A,Fin.cases_zero] using wi b
      obtain ⟨α,β,γ,ap,bp,gp,rel⟩ := tri
      have tr : PositiveTripleCancellation R0.x (p u).val G := by
        refine ⟨β,α,γ,bp,ap,gp,fun a=>?_⟩
        have h := rel a
        simp only [xu,xb,V,uv,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left] at h
        grind only
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u,bz,az,tr,?_,fzero⟩))))
      intro k no
      have h := all (uv k) (fun e=>no (uvI (e.trans xu))) (fun e=>uvn k (e.trans xb))
      simpa only [V,uv,Fin.cases_succ,Fin.addCases_left] using h
    · have az : (p u).weight=0 := by simpa only [xu,A,uv,Fin.cases_succ,Fin.addCases_left] using wi a
      have bz : (p w).weight=0 := by simpa only [xw,A,uv,Fin.cases_succ,Fin.addCases_left] using wi b
      have tr : PositiveTripleCancellation (p u).val (p w).val G := by
        simpa only [xu,xw,V,uv,Fin.cases_succ,Fin.addCases_left] using tri
      have D : CoordinateIndependent (Fin.cases (p w).val (fun _ : Fin 1=>G)) := by
        simpa only [xw,V,uv,Fin.cases_succ,Fin.addCases_left] using ti
      have IW : I u≠I w := fun e=>ne (xu.trans ((congrArg uv (ii e)).trans xw.symm))
      exact Or.inr (Or.inl ⟨I u,I w,e,IW,az,bz,tr,D⟩)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
