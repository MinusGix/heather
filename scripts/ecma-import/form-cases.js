function formCase(input) {
  const params = new URLSearchParams();
  for (const [k, v] of input) {
    params.append(String.fromCharCode(...k), String.fromCharCode(...v));
  }
  return params.toString();
}
