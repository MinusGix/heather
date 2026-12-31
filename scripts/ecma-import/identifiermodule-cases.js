// The module is a function declaration or an unreachable block. A
// syntax error can only come from parsing the module itself. Report
// other import failures as harness errors.
async function identifiermoduleCase(url) {
  try {
    await import(url);
    return ["compiled"];
  } catch (error) {
    if (error instanceof SyntaxError) return ["syntax"];
    throw error;
  }
}
