# Direct FunctionIR compiler

The CLI translates FunctionIR to `bytes_level::Program` for planning,
emission, and the machine proof. These modules keep the previous direct
lowering available for differential checks and historical proof fixtures.
Run `scripts/bytes-level-compare count_newlines` to compare one export.

## Migrating a proof fixture

Keep imports for the IR, machine contracts and shared helpers. Add the
narrowest import that supplies the old theorem or executable definition.

| A fixture that calls | Add this import |
| --- | --- |
| `Region::plan`, `Region::lower_planned`, `Node::choose_by` | `import function_ir_reference_flat;` |
| `StructuredRegion::plan`, `StructuredRegion::lower` | `import function_ir_reference_regions;` |
| `Function::plan`, `Function::emit_lent`, `Function::lowers`, `plan_program`, `lower_program_roomed` | `import function_ir_reference;` |
| `compiled_returns` and its variants | `import function_ir_reference_compile;` |
| `compiler_correct`, `compiled_computes`, `compiled_implements` and their variants | `import function_ir_reference_results;` |
| `Function::refused` or `Function::refusal_bytes` | `import function_ir_reference_refusal;` |

The results module re-exports the compile module. Both compile and refusal
re-export the direct lowering. For example, a test importing
`function_ir_lower_calls` and using `lower_program_planned` can keep its
theorem unchanged by adding `import function_ir_reference;`.

Use the shared lowering for new production certificates. The native support
manifest deliberately excludes these reference modules.
