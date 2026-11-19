//! `RuboCop::Server::CLI#run`, which `exe/rubocop` runs on `ARGV` before
//! `RuboCop::CLI`: it takes the server flags out of `ARGV` (exact spellings
//! only), validates their combination and decides whether the process ends
//! after the server command.

use super::rainbow::{Sgr, paint, warn_line};
use super::{CliExit, ParseEnv, default_args};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServerCommand {
    /// `--server`: start a server unless one runs, then inspect through it.
    Server,
    /// `--no-server`: stop a running server, then inspect in process.
    NoServer,
    RestartServer,
    StartServer,
    StopServer,
    ServerStatus,
}

impl ServerCommand {
    fn flag(self) -> &'static str {
        match self {
            ServerCommand::Server => "--server",
            ServerCommand::NoServer => "--no-server",
            ServerCommand::RestartServer => "--restart-server",
            ServerCommand::StartServer => "--start-server",
            ServerCommand::StopServer => "--stop-server",
            ServerCommand::ServerStatus => "--server-status",
        }
    }

    /// Whether the process exits after the command (`server_cli.exit?`),
    /// without running `RuboCop::CLI` at all.
    pub fn exits(self) -> bool {
        !matches!(self, ServerCommand::Server | ServerCommand::NoServer)
    }
}

/// What the server pre-pass decided.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ServerArgs {
    pub command: Option<ServerCommand>,
    /// False with `--no-detach` (run the server in the foreground).
    pub detach: bool,
    /// `Cache.cache_root_path` as read from a `--cache-root` argument.
    pub cache_root: Option<String>,
}

/// `SERVER_OPTIONS`, in upstream's order (which is the order errors list them).
const SERVER_OPTIONS: &[&str] = &[
    "--server",
    "--no-server",
    "--server-status",
    "--restart-server",
    "--start-server",
    "--stop-server",
    "--no-detach",
];

fn command_of(flag: &str) -> Option<ServerCommand> {
    Some(match flag {
        "--server" => ServerCommand::Server,
        "--no-server" => ServerCommand::NoServer,
        "--server-status" => ServerCommand::ServerStatus,
        "--restart-server" => ServerCommand::RestartServer,
        "--start-server" => ServerCommand::StartServer,
        "--stop-server" => ServerCommand::StopServer,
        _ => return None,
    })
}

/// Removes the server flags from `argv` (like `Array#delete`, every
/// occurrence) and validates them.
pub fn preprocess(argv: &mut Vec<String>, env: &ParseEnv) -> Result<ServerArgs, CliExit> {
    let error = |msg: String| CliExit {
        stdout: String::new(),
        stderr: warn_line(&paint(env.color, &msg, Sgr::Red)),
        status: 2,
    };
    let cache_root = fetch_cache_root_path_from(argv);

    let mut server_arguments: Vec<&str> = vec![];
    for opt in SERVER_OPTIONS {
        let before = argv.len();
        argv.retain(|a| a.as_str() != *opt);
        if argv.len() != before {
            server_arguments.push(opt);
        }
    }
    let detach = match server_arguments.iter().position(|a| *a == "--no-detach") {
        Some(i) => {
            server_arguments.remove(i);
            false
        }
        None => true,
    };
    if server_arguments.len() >= 2 {
        return Err(error(format!(
            "{} cannot be specified together.",
            server_arguments.join(", ")
        )));
    }
    let mut command = server_arguments.first().and_then(|f| command_of(f));
    let no_detach_ok = matches!(
        command,
        Some(ServerCommand::Server | ServerCommand::StartServer | ServerCommand::RestartServer)
    );
    if !detach && !no_detach_ok {
        let name = command.map(|c| c.flag()).unwrap_or("");
        return Err(error(format!(
            "{name} cannot be combined with --no-detach."
        )));
    }
    let allowed = if cache_root.is_some() { 2 } else { 1 };
    if let Some(c) = command
        && c.exits()
        && argv.len() > allowed
    {
        return Err(error(format!(
            "{} cannot be combined with {}.",
            c.flag(),
            argv[0]
        )));
    }
    if command.is_none() {
        // `ArgumentsEnv.read_as_arguments.delete('--server') ||
        // ArgumentsFile.read_as_arguments.delete('--server')`. A shellsplit
        // error here is not rescued by anything: Ruby dies with exit 1.
        let uncaught = |msg: String| CliExit {
            stdout: String::new(),
            stderr: format!("{msg} (ArgumentError)\n"),
            status: 1,
        };
        let from_env = default_args::from_env(env).map_err(uncaught)?;
        let found = from_env.iter().any(|a| a == "--server")
            || default_args::from_file(env)
                .map_err(uncaught)?
                .iter()
                .any(|a| a == "--server");
        if found {
            command = Some(ServerCommand::Server);
        }
    }
    Ok(ServerArgs {
        command,
        detach,
        cache_root,
    })
}

/// `fetch_cache_root_path_from(arguments)`.
fn fetch_cache_root_path_from(argv: &[String]) -> Option<String> {
    let i = argv.iter().position(|a| a.starts_with("--cache-root"))?;
    let a = &argv[i];
    if a.starts_with("--cache-root=") {
        // `split('=')[1]`, where `split` drops trailing empty fields.
        let mut parts: Vec<&str> = a.split('=').collect();
        while parts.last() == Some(&"") {
            parts.pop();
        }
        parts.get(1).map(|s| s.to_string())
    } else {
        argv.get(i + 1).cloned()
    }
}
