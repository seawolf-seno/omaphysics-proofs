import OmaphysicsProofs

/-!
Audits every model and prints it for people to read. Run by `node tools/check.mjs`.

A question counts as proved only if `Q.<name>.checked` states exactly the right thing about
`Facts.<name>` and rests on Lean's three standard axioms and nothing else. What teachers see
comes from here, so it is the model Lean checked and not a description of it.
-/

open Lean Meta Elab Command OmaphysicsProofs

/-- Unfold projections such as `m.T` when `m` is a known record, all the way down. -/
def clean (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if let .const n _ := e.getAppFn then
      if (← getProjectionFnInfo? n).isSome then
        let e' ← whnfR e
        if e' != e && !e'.isProj then return .visit e'
    return .continue)

def pretty (e : Expr) : MetaM String := do
  return (← ppExpr (← clean e)).pretty 400

def docOf (n : Name) : CoreM String := do
  return ((← findDocString? (← getEnv) n).getD "").trimAscii.toString.replace "\n" " "

/-- Helper ideas a model defines for itself, such as `speedFalls`, spelled out so that nothing
a teacher signs is hidden behind a name. -/
def helpers (q : Name) (es : Array Expr) : MetaM Json := do
  let mut names : Array Name := #[]
  for e in es do
    for n in e.getUsedConstants do
      if n.getPrefix == q && n != q ++ `Model && !names.contains n then names := names.push n
  let items ← names.mapM fun n => do
    let some v := (← getConstInfo n).value? | throwError "{n} has no definition"
    let doc ← docOf n
    if doc.isEmpty then throwError "{n} needs a description"
    let text ← lambdaTelescope v fun _ body => pretty body
    return Json.mkObj [("name", n.getString!), ("text", text), ("doc", doc)]
  return Json.arr items

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def exportOne (q : Name) : MetaM Json := do
  let name := q.getString!
  let thm := q ++ `checked
  let info ← getConstInfo thm
  let .thmInfo _ := info | throwError "{thm} is not a theorem"
  let stmt := info.type
  let kind ← match stmt.getAppFn.constName? with
    | some ``CheckedNumeric => pure "numeric"
    | some ``CheckedExpr => pure "expression"
    | some ``CheckedChoice => pure "choice"
    | _ => throwError "{thm} doesn't state one of the three checks"
  let facts := `OmaphysicsProofs.Facts ++ Name.mkSimple name
  unless stmt.appArg!.isConstOf facts do throwError "{thm} isn't about {facts}"
  let model := q ++ `Model
  unless (stmt.getArg! 0).isConstOf model do throwError "{thm} isn't about {model}"
  let axioms ← collectAxioms thm
  if let some bad := axioms.find? (!standardAxioms.contains ·) then throwError "{thm} uses {bad}"
  let ctor := getStructureCtor (← getEnv) model
  forallTelescope ctor.type fun xs _ => do
    let self := mkAppN (mkConst ctor.name) xs
    let mut unknowns := #[]
    let mut conditions := #[]
    let mut shown : Array Expr := #[]
    for x in xs do
      let field := (← x.fvarId!.getUserName)
      let doc ← docOf (model ++ field)
      let ty ← inferType x
      shown := shown.push ty
      if ← isProp ty then
        let role := (field.toString.splitOn "_").head!
        conditions := conditions.push (Json.mkObj [("field", field.toString), ("role", role), ("text", ← pretty ty), ("doc", doc)])
      else
        if doc.isEmpty then throwError "{model}.{field} needs a description"
        unknowns := unknowns.push (Json.mkObj [("name", field.toString), ("type", ← pretty ty), ("doc", doc)])
    let plain ← docOf model
    if plain.isEmpty then throwError "{model} needs a plain-English description"
    let mut out := [("name", Json.str name), ("kind", Json.str kind), ("plain", Json.str plain),
      ("unknowns", Json.arr unknowns), ("conditions", Json.arr conditions)]
    let args := stmt.getAppArgs
    if kind == "choice" then
      let claim := args[1]!
      let mut claims := #[]
      for c in [``Choice.a, ``Choice.b, ``Choice.c, ``Choice.d, ``Choice.e, ``Choice.f] do
        let e := mkApp2 claim self (mkConst c)
        let some e ← delta? e | throwError "{claim} can't be unfolded"
        let e ← whnfCore e.headBeta
        unless e.isConstOf ``False do
          shown := shown.push e
          claims := claims.push (Json.mkObj [("id", c.getString!), ("text", ← pretty e)])
      out := out ++ [("claims", Json.arr claims)]
    else
      let answer := args[if kind == "numeric" then 1 else 3]!
      out := out ++ [("answer", Json.str (← pretty (mkApp answer self).headBeta))]
    return Json.mkObj (out ++ [("helpers", ← helpers q shown)])

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- Our own modules only: walking all of Mathlib takes minutes.
  let ours := (env.header.moduleNames.zip env.header.moduleData).foldl (init := #[]) fun acc (m, d) =>
    if (`OmaphysicsProofs.Models).isPrefixOf m then acc ++ d.constNames else acc
  let ending (last : String) := ours.filterMap fun n => match n with
    | .str p s => if s == last && p.getPrefix == `OmaphysicsProofs.Q then some p else none
    | _ => none
  let qs := ending "checked"
  -- A model without its theorem is unfinished work and must not pass quietly.
  let models := ending "Model"
  for m in models do unless qs.contains m do throwError "{m} has a model but no `checked` theorem"
  let out ← (qs.qsort (·.toString < ·.toString)).mapM fun q => liftTermElabM (exportOne q)
  IO.println ("MODELS " ++ (Json.arr out).compress)
