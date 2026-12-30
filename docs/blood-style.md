# How the Blood code is written

RuboCop 1.92.3's output is the contract. Everything behind it is ours to shape,
so write each file the way you would if no other implementation existed.
[style_select_by_kind.blood](../src/cops/style_select_by_kind.blood) is the
model for a cop.

## Shape

- A file reads top down: constants, `configure`, `Configured`, `investigate`,
  then the helpers in the order they are first needed.
- A cop has `COP_NAME`, `COP`, `AUTOCORRECTS` if its corrections run natively,
  and `pub fn configure(options, config)`. There is no empty marker struct.
- Only what other files use is `pub`. The rest is `priv`.
- Prefer a function that returns an offense or a list to a struct that collects
  them. Keep a struct for real state, and put what it reads in it too: no
  second "context" parameter travelling beside it.
- One idea per function, and few enough branches to hold in your head. Split
  long conditions into named steps.
- Delete parameters, fields, variants and helpers that nothing uses.

## Names

- Name things for what they are: `call`, `receiver`, `selector`, `cop`. Never
  `self_`, `x1_`, `t3_`, `o2_`, `k7_` or `v_cx`.
- Write `Options`, `Config`, `Context` in full.

## Language

- `node.parameters()?` in a function returning an `Option`, `??` for a
  fallback, `let .Some(x) = y else { return }` to leave early, `if y is .Some(x)
  && ...` to test. Not a `match` that unwraps.
- `.Some(x)`, `.None`, `.Convention`: leave out the type where it is known.
- Test a node's type with `node.kind() == .HashNode` or `match node.kind() {
  .StringNode | .XStringNode => .. }`. Call `as_*_node` only to use the result.
- Comprehensions build lists: `[n.location() for n in list.iter() if keep(n)]`.
- No parentheses round a whole expression, no block used as a value where a
  function would do, no `return` in tail position.
- Use `std` before `rs`. The `rs` helpers copy another language's library and are
  going away: `rs.opt.unwrap`, `rs.seq.extend`, `rs.iter` and the like have a
  direct Blood spelling. Do not add a use of one.
- Offenses: `rn.offense.Offense.new(COP_NAME, message, begin, end)`, then
  `.corrected_by([edits])` or `.corrected_with(corrector)`. Edits:
  `Edit.replace`, `Edit.insert`, `Edit.remove`.

## Speed

- Leave as early and as cheaply as possible: test the kind or the name first,
  locations next, and build text only for an offense that will be reported.
- Visit `file.nodes().ids_of(kind)` or `.calls()`, not the whole tree. Walk the
  tree yourself only when order or nesting matters.
- Allocate nothing on the path where there is no offense. `list.at(i)`,
  `list.any { .. }`, `.all`, `.find` and `.count` do not copy a node list;
  `list.iter()` does. Slice source bytes instead of cloning them.
- Never repeat a scan of the file for each node. Compute it once, when the
  first node needs it.
- Compile a regexp once, in `configure`, and prefer a byte test to a regexp.

## Worth knowing

- `match` takes no byte strings, and `test` is a keyword.
- `let xs: Vec<T> = [x]` needs its type, or it is a fixed array.
- After an arm that ends in an expression, spell out the next arm's enum: a
  leading `.name` would read as a field.
- A view bound by `if .. is` cannot leave its branch. Pass it to a helper.
- Read a view field of a struct again after changing the struct, or pass the
  view separately.
- `blood build` reports some ownership errors that `blood check` misses.
- Look in `src/shapes.blood`, `src/cops/util` and `src/cops/mixins` before
  writing a helper: comments in a range (`comments_help`), skipping spaces
  (`range_help`), attribute writes, local variables and parameter names are there.

## Comments

- Name the RuboCop method a function answers for (``/// `receiver_allowed?```)
  and explain behaviour that would surprise a reader. Keep existing notes about
  RuboCop's quirks: they record real bugs we must reproduce.
- Do not narrate the code, and do not mention Rust.
