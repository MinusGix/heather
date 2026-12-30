function opaqueCase(input) {
  const url = new URL("data:" + input);
  const before = url.pathname;
  url.searchParams.delete("test");
  return [before, url.pathname];
}
