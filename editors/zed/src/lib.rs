use zed_extension_api::{self as zed, LanguageServerId, Result};

struct HeatherExtension;

impl zed::Extension for HeatherExtension {
    fn new() -> Self {
        Self
    }

    fn language_server_command(
        &mut self,
        _language_server_id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<zed::Command> {
        let command = worktree.which("heather").ok_or_else(|| {
            "heather is not on PATH; install it with `cargo install --path crates/k1-cli`"
                .to_string()
        })?;
        Ok(zed::Command {
            command,
            args: vec!["lsp".to_string()],
            env: Default::default(),
        })
    }
}

zed::register_extension!(HeatherExtension);
